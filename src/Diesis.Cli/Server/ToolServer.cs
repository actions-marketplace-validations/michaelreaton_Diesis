// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json;
using System.Threading;

namespace Diesis.Cli.Server;

/// <summary>What a tool says.</summary>
/// <param name="Text">What the model that asked reads.</param>
/// <param name="IsError">Whether the call itself failed. A rejected proof is an answer and no error.</param>
internal sealed record ToolAnswer(string Text, bool IsError = false);

/// <summary>One argument of a tool. All of them are texts.</summary>
internal sealed record ToolArgument(string Name, string Description, bool Required);

/// <summary>Something the server can be asked to do.</summary>
/// <param name="Name">Its name.</param>
/// <param name="Description">What it does and when to use it, for the model that chooses.</param>
/// <param name="Arguments">What it takes.</param>
/// <param name="Call">Does it. Arguments the caller left out are missing from the dictionary.</param>
internal sealed record ServerTool(
    string Name, string Description, IReadOnlyList<ToolArgument> Arguments,
    Func<IReadOnlyDictionary<string, string>, CancellationToken, ToolAnswer> Call);

/// <summary>
/// The Model Context Protocol over two streams: a message a line, JSON-RPC 2.0, tools alone.
/// </summary>
/// <remarks>
/// <para>
/// Calls are answered one after another in the order they come, on a thread of their own, so
/// that a request to cancel one, or a ping, is read while it runs. The server writes nothing
/// to the output but messages.
/// </para>
/// <para>
/// It ends when its input has ended and every call that came before is answered.
/// </para>
/// </remarks>
internal sealed class ToolServer(IReadOnlyList<ServerTool> tools, string instructions, string version)
{
    /// <summary>The versions of the protocol this server speaks, the newest first. They do not differ in what it uses.</summary>
    internal static readonly string[] Protocols = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];

    private const int ParseError = -32700, InvalidRequest = -32600, NoSuchMethod = -32601, InvalidArguments = -32602, InternalError = -32603;

    private sealed record Call(string Id, ServerTool Tool, IReadOnlyDictionary<string, string> Arguments, CancellationTokenSource Cancelled);

    private sealed class Refusal(int code, string message) : Exception(message)
    {
        public int Code { get; } = code;
    }

    private readonly Dictionary<string, ServerTool> _tools = tools.ToDictionary(static t => t.Name, StringComparer.Ordinal);
    private readonly Queue<Call> _waiting = new();
    private readonly Dictionary<string, Call> _open = new(StringComparer.Ordinal);
    private readonly Lock _writing = new();
    private Stream _output = Stream.Null;
    private bool _ended;

    /// <summary>Serves until the input ends and the last call is answered.</summary>
    public void Run(Stream input, Stream output)
    {
        _output = output;
        var worker = new Thread(AnswerCalls) { IsBackground = true, Name = "diesis tool calls" };
        worker.Start();
        try
        {
            using var lines = new StreamReader(input, new UTF8Encoding(false), detectEncodingFromByteOrderMarks: false, leaveOpen: true);
            while (lines.ReadLine() is { } line)
                if (line.Length != 0) Receive(line);
        }
        finally
        {
            lock (_waiting)
            {
                _ended = true;
                Monitor.PulseAll(_waiting);
            }
            worker.Join();
        }
    }

    // One message of the client. Whatever it is, the server goes on.
    private void Receive(string line)
    {
        JsonDocument message;
        try
        {
            message = JsonDocument.Parse(line);
        }
        catch (JsonException)
        {
            Error("null", ParseError, "This line is no JSON.");
            return;
        }

        using (message)
        {
            JsonElement root = message.RootElement;
            string? id = null;
            try
            {
                if (root.ValueKind != JsonValueKind.Object) throw new Refusal(InvalidRequest, "A message is one JSON object.");
                if (root.TryGetProperty("id", out JsonElement given))
                {
                    if (given.ValueKind is not (JsonValueKind.String or JsonValueKind.Number)) throw new Refusal(InvalidRequest, "An id is a text or a number.");
                    id = given.GetRawText();
                }
                if (!root.TryGetProperty("method", out JsonElement named) || named.ValueKind != JsonValueKind.String)
                {
                    // An answer: this server asks nothing, so it is to nobody.
                    if (id is not null && (root.TryGetProperty("result", out _) || root.TryGetProperty("error", out _))) return;
                    throw new Refusal(InvalidRequest, "The message names no method.");
                }

                JsonElement parameters = root.TryGetProperty("params", out JsonElement p) ? p : default;
                if (id is null) Notice(named.GetString()!, parameters);
                else Request(id, named.GetString()!, parameters);
            }
            catch (Refusal refusal)
            {
                // Nothing is said about a notification.
                if (id is not null || refusal.Code == InvalidRequest) Error(id ?? "null", refusal.Code, refusal.Message);
            }
        }
    }

    private void Notice(string method, JsonElement parameters)
    {
        if (method != "notifications/cancelled" || parameters.ValueKind != JsonValueKind.Object
            || !parameters.TryGetProperty("requestId", out JsonElement id)) return;
        lock (_waiting)
            if (_open.TryGetValue(id.GetRawText(), out Call? call)) call.Cancelled.Cancel();
    }

    private void Request(string id, string method, JsonElement parameters)
    {
        switch (method)
        {
            case "initialize":
                Result(id, w => Introduce(w, parameters));
                break;
            case "ping":
                Result(id, static _ => { });
                break;
            case "tools/list":
                Result(id, List);
                break;
            case "tools/call":
                Enter(id, parameters);
                break;
            default:
                throw new Refusal(NoSuchMethod, $"This server has no method '{method}'.");
        }
    }

    private void Introduce(Utf8JsonWriter w, JsonElement parameters)
    {
        string? asked = parameters.ValueKind == JsonValueKind.Object && parameters.TryGetProperty("protocolVersion", out JsonElement v)
            && v.ValueKind == JsonValueKind.String ? v.GetString() : null;
        w.WriteString("protocolVersion", Protocols.Contains(asked) ? asked : Protocols[0]);
        w.WriteStartObject("capabilities");
        w.WriteStartObject("tools");
        w.WriteEndObject();
        w.WriteEndObject();
        w.WriteStartObject("serverInfo");
        w.WriteString("name", "diesis");
        w.WriteString("version", version);
        w.WriteEndObject();
        w.WriteString("instructions", instructions);
    }

    private void List(Utf8JsonWriter w)
    {
        w.WriteStartArray("tools");
        foreach (ServerTool tool in tools)
        {
            w.WriteStartObject();
            w.WriteString("name", tool.Name);
            w.WriteString("description", tool.Description);
            w.WriteStartObject("inputSchema");
            w.WriteString("type", "object");
            w.WriteStartObject("properties");
            foreach (ToolArgument argument in tool.Arguments)
            {
                w.WriteStartObject(argument.Name);
                w.WriteString("type", "string");
                w.WriteString("description", argument.Description);
                w.WriteEndObject();
            }
            w.WriteEndObject();
            w.WriteStartArray("required");
            foreach (ToolArgument argument in tool.Arguments)
                if (argument.Required) w.WriteStringValue(argument.Name);
            w.WriteEndArray();
            w.WriteBoolean("additionalProperties", false);
            w.WriteEndObject();
            w.WriteStartObject("annotations");
            w.WriteBoolean("readOnlyHint", true);
            w.WriteBoolean("openWorldHint", false);
            w.WriteEndObject();
            w.WriteEndObject();
        }
        w.WriteEndArray();
    }

    private void Enter(string id, JsonElement parameters)
    {
        if (parameters.ValueKind != JsonValueKind.Object || !parameters.TryGetProperty("name", out JsonElement named)
            || named.ValueKind != JsonValueKind.String) throw new Refusal(InvalidArguments, "The call names no tool.");
        if (!_tools.TryGetValue(named.GetString()!, out ServerTool? tool))
            throw new Refusal(InvalidArguments, $"There is no tool '{named.GetString()}'. There are: {string.Join(", ", _tools.Keys)}.");

        var arguments = new Dictionary<string, string>(StringComparer.Ordinal);
        if (parameters.TryGetProperty("arguments", out JsonElement given) && given.ValueKind != JsonValueKind.Null)
        {
            if (given.ValueKind != JsonValueKind.Object) throw new Refusal(InvalidArguments, "The arguments are one JSON object.");
            foreach (JsonProperty argument in given.EnumerateObject())
            {
                if (tool.Arguments.All(a => a.Name != argument.Name))
                    throw new Refusal(InvalidArguments, $"'{tool.Name}' takes no '{argument.Name}'. It takes: {string.Join(", ", tool.Arguments.Select(static a => a.Name))}.");
                if (argument.Value.ValueKind != JsonValueKind.String) throw new Refusal(InvalidArguments, $"'{argument.Name}' is a text.");
                if (!arguments.TryAdd(argument.Name, argument.Value.GetString()!)) throw new Refusal(InvalidArguments, $"'{argument.Name}' is given twice.");
            }
        }
        foreach (ToolArgument argument in tool.Arguments)
            if (argument.Required && !arguments.ContainsKey(argument.Name))
                throw new Refusal(InvalidArguments, $"'{tool.Name}' needs '{argument.Name}': {argument.Description}");

        lock (_waiting)
        {
            var call = new Call(id, tool, arguments, new CancellationTokenSource());
            if (!_open.TryAdd(id, call)) throw new Refusal(InvalidRequest, "A call with this id is still open.");
            _waiting.Enqueue(call);
            Monitor.PulseAll(_waiting);
        }
    }

    private void AnswerCalls()
    {
        while (true)
        {
            Call? call;
            lock (_waiting)
            {
                while (!_waiting.TryDequeue(out call))
                {
                    if (_ended) return;
                    Monitor.Wait(_waiting);
                }
            }

            ToolAnswer? answer = null;
            string? fault = null;
            try
            {
                call.Cancelled.Token.ThrowIfCancellationRequested();
                answer = call.Tool.Call(call.Arguments, call.Cancelled.Token);
            }
            catch (OperationCanceledException) when (call.Cancelled.IsCancellationRequested)
            {
                // Who cancels a call wants no answer to it.
            }
            catch (Exception ex)
            {
                fault = $"The tool failed, which says nothing about the proof: {ex.GetType().Name}: {ex.Message}";
            }

            lock (_waiting) _open.Remove(call.Id);
            if (fault is not null) Error(call.Id, InternalError, fault);
            else if (answer is not null) Result(call.Id, w => Write(w, answer));
            call.Cancelled.Dispose();
        }
    }

    private static void Write(Utf8JsonWriter w, ToolAnswer answer)
    {
        w.WriteStartArray("content");
        w.WriteStartObject();
        w.WriteString("type", "text");
        w.WriteString("text", answer.Text);
        w.WriteEndObject();
        w.WriteEndArray();
        w.WriteBoolean("isError", answer.IsError);
    }

    private void Result(string id, Action<Utf8JsonWriter> write) => Send(id, w =>
    {
        w.WriteStartObject("result");
        write(w);
        w.WriteEndObject();
    });

    private void Error(string id, int code, string message) => Send(id, w =>
    {
        w.WriteStartObject("error");
        w.WriteNumber("code", code);
        w.WriteString("message", message);
        w.WriteEndObject();
    });

    // A message is made first and then written as a whole, so that no other gets between.
    private void Send(string id, Action<Utf8JsonWriter> write)
    {
        using var message = new MemoryStream();
        using (var w = new Utf8JsonWriter(message))
        {
            w.WriteStartObject();
            w.WriteString("jsonrpc", "2.0");
            w.WritePropertyName("id");
            w.WriteRawValue(id);
            write(w);
            w.WriteEndObject();
        }
        message.WriteByte((byte)'\n');
        lock (_writing)
        {
            try
            {
                _output.Write(message.GetBuffer(), 0, (int)message.Length);
                _output.Flush();
            }
            catch (IOException)
            {
                // The client is gone. The end of the input follows.
            }
        }
    }
}
