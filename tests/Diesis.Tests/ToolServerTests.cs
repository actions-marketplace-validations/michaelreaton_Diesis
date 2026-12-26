// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Pipelines;
using System.Linq;
using System.Text;
using System.Text.Json.Nodes;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli.Server;
using Xunit;

namespace Diesis.Tests;

/// <summary>The messages of <c>diesis mcp</c>: what it answers to what, and that nothing sent to it ends it.</summary>
public sealed class ToolServerTests
{
    private static readonly ServerTool Echo = new("echo", "Says it again.", [new("text", "What to say.", Required: true), new("loud", "Any text for loud.", Required: false)],
        static (a, _) => new ToolAnswer(a.ContainsKey("loud") ? a["text"].ToUpperInvariant() : a["text"]));

    private static readonly ServerTool Fails = new("fails", "Fails.", [], static (_, _) => throw new InvalidOperationException("planted"));

    private static JsonObject[] Talk(IReadOnlyList<ServerTool> tools, params string[] lines)
    {
        var output = new MemoryStream();
        new ToolServer(tools, "Use it.", "2.0.0-test").Run(new MemoryStream(Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n")), output);
        return [.. Encoding.UTF8.GetString(output.ToArray()).Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(static l => JsonNode.Parse(l)!.AsObject())];
    }

    private static string Request(int id, string method, string parameters = "{}")
        => $$"""{"jsonrpc":"2.0","id":{{id}},"method":"{{method}}","params":{{parameters}}}""";

    [Theory]
    [InlineData("2025-06-18", "2025-06-18")]
    [InlineData("2024-11-05", "2024-11-05")]
    [InlineData("1999-01-01", "2025-11-25")]
    public void It_introduces_itself_in_a_version_of_the_protocol_both_know(string asked, string answered)
    {
        JsonObject answer = Assert.Single(Talk([Echo], Request(1, "initialize", $$$"""{"protocolVersion":"{{{asked}}}","capabilities":{},"clientInfo":{"name":"t","version":"1"} }"""),
            """{"jsonrpc":"2.0","method":"notifications/initialized"}"""));
        Assert.Equal("2.0", answer["jsonrpc"]!.GetValue<string>());
        Assert.Equal(1, answer["id"]!.GetValue<int>());
        Assert.Equal(answered, answer["result"]!["protocolVersion"]!.GetValue<string>());
        Assert.Equal("diesis", answer["result"]!["serverInfo"]!["name"]!.GetValue<string>());
        Assert.NotNull(answer["result"]!["capabilities"]!["tools"]);
    }

    [Fact]
    public void It_lists_its_tools_with_what_they_take()
    {
        JsonNode tool = Assert.Single(Assert.Single(Talk([Echo], Request(1, "tools/list")))["result"]!["tools"]!.AsArray())!;
        Assert.Equal("echo", tool["name"]!.GetValue<string>());
        Assert.Equal("string", tool["inputSchema"]!["properties"]!["loud"]!["type"]!.GetValue<string>());
        Assert.Equal("text", Assert.Single(tool["inputSchema"]!["required"]!.AsArray())!.GetValue<string>());
        Assert.True(tool["annotations"]!["readOnlyHint"]!.GetValue<bool>());
    }

    [Fact]
    public void It_calls_tools_in_the_order_they_are_asked()
    {
        JsonObject[] answers = Talk([Echo], [.. Enumerable.Range(1, 20).Select(static i =>
            Request(i, "tools/call", $$$"""{"name":"echo","arguments":{"text":"a{{{i}}}\n\"ü\""} }"""))]);
        Assert.Equal(Enumerable.Range(1, 20), answers.Select(static a => a["id"]!.GetValue<int>()));
        Assert.Equal("a3\n\"ü\"", answers[2]["result"]!["content"]![0]!["text"]!.GetValue<string>());
        Assert.Equal("a3\n\"ü\"", answers[2]["result"]!["content"]![0]!["text"]!.GetValue<string>());
        Assert.False(answers[2]["result"]!["isError"]!.GetValue<bool>());
    }

    [Theory]
    [InlineData("nonsense", -32700, null)]
    [InlineData("{\"a\":", -32700, null)]
    [InlineData("[]", -32600, null)]
    [InlineData("3", -32600, null)]
    [InlineData("""{"jsonrpc":"2.0","id":[1],"method":"ping"}""", -32600, null)]
    [InlineData("""{"jsonrpc":"2.0","id":7}""", -32600, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"resources/list"}""", -32601, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call"}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"other"}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"echo"}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"echo","arguments":{"text":1}}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"echo","arguments":[]}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"echo","arguments":{"text":"a","more":"b"}}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"echo","arguments":{"text":"a","text":"b"}}}""", -32602, 7)]
    [InlineData("""{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fails"}}""", -32603, 7)]
    public void What_it_cannot_answer_is_an_error_and_the_next_message_is_answered(string line, int code, int? id)
    {
        JsonObject[] answers = Talk([Echo, Fails], line, "", """{"jsonrpc":"2.0","id":"next","method":"ping"}""");
        Assert.Equal(2, answers.Length);
        JsonObject error = Assert.Single(answers, static a => a.ContainsKey("error"));
        Assert.Equal(code, error["error"]!["code"]!.GetValue<int>());
        Assert.Equal(id, error["id"]?.GetValue<int>());
        Assert.Equal("next", Assert.Single(answers, static a => a.ContainsKey("result"))["id"]!.GetValue<string>());
    }

    [Fact]
    public void Notifications_and_answers_get_no_answer()
        => Assert.Empty(Talk([Echo],
            """{"jsonrpc":"2.0","method":"notifications/other"}""",
            """{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":99}}""",
            """{"jsonrpc":"2.0","method":"notifications/cancelled"}""",
            """{"jsonrpc":"2.0","id":5,"result":{}}"""));

    [Fact]
    public async Task A_call_can_be_cancelled_while_it_runs_and_the_server_answers_others()
    {
        using var started = new ManualResetEventSlim();
        var waits = new ServerTool("waits", "Waits.", [], (_, stop) =>
        {
            started.Set();
            stop.WaitHandle.WaitOne();
            stop.ThrowIfCancellationRequested();
            return new ToolAnswer("never");
        });
        var input = new Pipe();
        var output = new Pipe();
        Task server = Task.Run(() =>
        {
            new ToolServer([waits, Echo], "", "t").Run(input.Reader.AsStream(), output.Writer.AsStream());
            output.Writer.Complete();
        });
        async Task Send(string line) => await input.Writer.WriteAsync(Encoding.UTF8.GetBytes(line + "\n"));
        using var answers = new StreamReader(output.Reader.AsStream());

        await Send(Request(1, "tools/call", """{"name":"waits"}"""));
        await Send(Request(2, "tools/call", """{"name":"echo","arguments":{"text":"after"}}"""));
        started.Wait();
        await Send(Request(3, "ping"));
        Assert.Contains("\"id\":3", await answers.ReadLineAsync(), StringComparison.Ordinal);
        await Send(Request(1, "tools/call", """{"name":"echo","arguments":{"text":"x"}}"""));
        Assert.Contains("-32600", await answers.ReadLineAsync(), StringComparison.Ordinal);
        await Send("""{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}""");
        string? last = await answers.ReadLineAsync();
        Assert.Contains("\"id\":2", last, StringComparison.Ordinal);
        Assert.Contains("after", last, StringComparison.Ordinal);

        await input.Writer.CompleteAsync();
        Assert.Null(await answers.ReadLineAsync());
        await server;
    }
}
