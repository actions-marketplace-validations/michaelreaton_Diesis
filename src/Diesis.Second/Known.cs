// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Text;

namespace Diesis.Second;

/// <summary>An operation on numerals or byte array literals that can be computed directly.</summary>
/// <param name="Needs">An operation its equations are stated with, which must be verified first.</param>
internal sealed record Operation(
    int Arity,
    Func<BigInteger, BigInteger, BigInteger>? Compute = null,
    Func<BigInteger, BigInteger, bool>? Test = null,
    bool OnBytes = false,
    string? Needs = null);

/// <summary>
/// The constants the kernel knows by name: numerals, strings, byte arrays and arithmetic
/// (type_checker.cpp, reduce_nat, infer_lit; inductive.cpp, nat_lit_to_constructor and after).
/// </summary>
/// <remarks>
/// Lean trusts that a constant called <c>Nat.add</c> adds, because its own library says so. A file can
/// say something else, so here nothing is computed before the file's own definition is found to
/// give the same: either its defining equations hold for variables, or the definition with all it
/// uses is word for word one that Lean ships (<see cref="Fingerprint"/>). Otherwise the definition is
/// unfolded like any other, which is slow and always right.
/// </remarks>
internal sealed class Known
{
    private static readonly UTF8Encoding Utf8 = new(false, true);

    /// <summary>type_checker.cpp, LEAN_NAT_MAX_SIZE_DEFAULT: Lean refuses larger numerals.</summary>
    private const int MaxNumeralBytes = 128 * 1024 * 1024;

    private readonly Run _run;
    private readonly Terms _t;
    private readonly Dictionary<Name, (string Name, Operation Operation)> _operations;
    private readonly Dictionary<Name, bool> _verified = [];
    private readonly Name _nat, _string, _byteArray;
    private readonly HashSet<Expr> _seen = [];
    private bool _hasNat, _hasString, _hasBytes;

    public Known(Run run)
    {
        _run = run;
        _t = run.Terms;
        Names n = _t.Names;
        (_nat, Zero, Succ) = (n.Of("Nat"), n.Of("Nat.zero"), n.Of("Nat.succ"));
        (True, False) = (n.Of("Bool.true"), n.Of("Bool.false"));
        (_string, _byteArray, StringOfList) = (n.Of("String"), n.Of("ByteArray"), n.Of("String.ofList"));
        (QuotMk, QuotLift, QuotInd) = (n.Of("Quot.mk"), n.Of("Quot.lift"), n.Of("Quot.ind"));
        EagerReduce = n.Of("eagerReduce");
        _operations = new Dictionary<string, Operation>
        {
            ["Nat.add"] = new(2, BigInteger.Add),
            ["Nat.sub"] = new(2, (x, y) => x > y ? x - y : 0),
            ["Nat.mul"] = new(2, BigInteger.Multiply, Needs: "Nat.add"),
            ["Nat.pow"] = new(2, Power, Needs: "Nat.mul"),
            ["Nat.beq"] = new(2, Test: (x, y) => x == y),
            ["Nat.ble"] = new(2, Test: (x, y) => x <= y),
            ["Nat.div"] = new(2, (x, y) => y.IsZero ? 0 : x / y),
            ["Nat.mod"] = new(2, (x, y) => y.IsZero ? x : x % y),
            ["Nat.gcd"] = new(2, BigInteger.GreatestCommonDivisor),
            ["Nat.land"] = new(2, (x, y) => x & y),
            ["Nat.lor"] = new(2, (x, y) => x | y),
            ["Nat.xor"] = new(2, (x, y) => x ^ y),
            ["Nat.shiftLeft"] = new(2, ShiftLeft, Needs: "Nat.mul"),
            ["Nat.shiftRight"] = new(2, (x, y) => y > int.MaxValue ? 0 : x >> (int)y, Needs: "Nat.div"),
        }.Concat(run.Rules < 38 ? [] : new Dictionary<string, Operation>
        {
            ["ByteArray.size"] = new(1, OnBytes: true),
            ["ByteArray.getAsNat!"] = new(2, OnBytes: true),
        }).ToDictionary(p => n.Of(p.Key), p => (p.Key, p.Value));
    }

    public Name Zero { get; }
    public Name Succ { get; }
    public Name True { get; }
    public Name False { get; }
    public Name StringOfList { get; }
    public Name QuotMk { get; }
    public Name QuotLift { get; }
    public Name QuotInd { get; }
    public Name EagerReduce { get; }

    /// <summary>The operations whose definition in the file was not recognized and is unfolded.</summary>
    public IEnumerable<string> Unverified => _verified.Where(p => !p.Value).Select(p => _operations[p.Key].Name);

    /// <summary>What was taken as Lean takes it, though nothing shows that it is right. With it there is no acceptance.</summary>
    public string? Doubt { get; private set; }

    /// <summary>nat_size_in_bytes: whole machine words, at least one.</summary>
    private static long Size(BigInteger n) => (n.GetByteCount(isUnsigned: true) + 7) / 8 * 8L;

    /// <summary>check_nat_size.</summary>
    public static void CheckSize(BigInteger n) => CheckSize(Size(n));

    private static void CheckSize(long bytes)
    {
        if (bytes > MaxNumeralBytes)
        {
            throw new RefusedException("a numeral larger than 128 MB");
        }
    }

    /// <summary>get_count_arg: exponents and shifts beyond 32 bits are refused.</summary>
    private static long Count(BigInteger n) =>
        n <= uint.MaxValue ? (long)n : throw new RefusedException("an exponent or shift of more than 32 bits");

    /// <summary>reduce_pow.</summary>
    private static BigInteger Power(BigInteger x, BigInteger y)
    {
        long count = Count(y);
        if (x > 1 && count != 0 && Size(x) > MaxNumeralBytes / count)
        {
            throw new RefusedException("a power larger than 128 MB");
        }

        return x <= 1 ? (count == 0 ? 1 : x) : BigInteger.Pow(x, (int)count);
    }

    /// <summary>reduce_shiftLeft.</summary>
    private static BigInteger ShiftLeft(BigInteger x, BigInteger y)
    {
        if (x.IsZero)
        {
            return x;
        }

        long count = Count(y);
        CheckSize(Size(x) + (count / 8) + 1);
        return x << (int)count;
    }

    // ---------------------------------------------------------------- the types of literals

    /// <summary>Whether <c>Nat</c> is the inductive type with <c>zero</c> and <c>succ</c>, in this order.</summary>
    public bool HasNat(Environment env)
    {
        if (!_hasNat && env.Find(_nat) is Inductive { Params.Length: 0, NumParams: 0, NumIndices: 0 } nat
            && nat.All.Length == 1 && nat.Constructors.AsSpan().SequenceEqual([Zero, Succ])
            && env.Find(Zero) is Constructor zero && env.Find(Succ) is Constructor succ)
        {
            // Lean does not ask how the file writes the types of the three.
            Expr type = _t.Const(_nat);
            Checker checker = new(_run, env, []);
            _hasNat = checker.Equal(nat.Type, _t.Sort(_t.Levels.One)) && checker.Equal(zero.Type, type) && checker.Equal(succ.Type, _t.Pi(type, type));
        }

        return _hasNat;
    }

    /// <summary>infer_lit of a numeral.</summary>
    public Expr NatType(Environment env) => HasNat(env)
        ? _t.Const(_nat)
        : throw new RefusedException("a numeral, but 'Nat' is not declared as in Lean");

    /// <summary>
    /// infer_lit of a string. Lean gives it the type String and trusts that this is its own. Up to 4.37 it stands for
    /// <c>String.ofList</c> of its characters, and it is enough that this has the type String. From 4.38 on it stands
    /// for the structure of its bytes and a proof that these are allowed.
    /// </summary>
    public Expr StringType(Environment env, Expr literal)
    {
        Expr type = _t.Const(_string);
        if (_hasString || _seen.Contains(literal))
        {
            return type;
        }

        if (_run.Rules < 38)
        {
            MustHaveType(env, StringToList(env, _t.String("ab")), type);
            _hasString = true;
            return type;
        }

        BytesType(env);
        if (Structure(env, _string) is not { NumFields: 2, Type.Kind: ExprKind.Pi } c || c.Type.A != _t.Const(_byteArray))
        {
            throw new RefusedException("a string, but 'String' is not declared as in Lean");
        }

        // All bytes of a string are UTF-8, so there is a proof for each. Of another condition nothing is known.
        if (c.Type.B.Kind == ExprKind.Pi && c.Type.B.A == _t.App(_t.Const("ByteArray.IsValidUTF8"), _t.BVar(0))
            && Fingerprint.IsLeans(env, "ByteArray.IsValidUTF8", _t.Names))
        {
            _hasString = true;
        }
        else
        {
            _seen.Add(literal);
            if (!IsShown(env, literal, type))
            {
                Doubt ??= "a string, and the file does not show that its bytes are what its 'String' asks for";
            }
        }

        return type;
    }

    /// <summary>
    /// Whether <c>String.ofList</c> of the characters is a string with just these bytes. Then the file itself has the
    /// value that the literal stands for, with the proof in it, whatever its <c>String</c> asks for.
    /// </summary>
    private bool IsShown(Environment env, Expr literal, Expr type)
    {
        if (env.Find(StringOfList) is null)
        {
            return false;
        }

        Checker checker = new(_run, env, []);
        try
        {
            Expr made = StringToList(env, literal);
            return checker.Equal(checker.Check(made), type)
                && checker.Equal(_t.Proj(_string, 0, made), _t.Bytes(Utf8.GetBytes(literal.Text)));
        }
        catch (RefusedException)
        {
            return false;
        }
    }

    /// <summary>infer_lit of a byte array, which stands for the structure of the array of its bytes.</summary>
    public Expr BytesType(Environment env)
    {
        if (!_hasBytes)
        {
            if (Structure(env, _byteArray) is not { Type.Kind: ExprKind.Pi, NumFields: 1 } c)
            {
                throw new RefusedException("a byte array, but 'ByteArray' is not declared as in Lean");
            }

            MustHaveType(env, BytesToArray([1, 2]), c.Type.A);
            _hasBytes = true;
        }

        return _t.Const(_byteArray);
    }

    /// <summary>The constructor of a structure without parameters that has projections and eta.</summary>
    private static Constructor? Structure(Environment env, Name name) =>
        env.Find(name) is Inductive { Params.Length: 0, NumParams: 0, HasEta: true } s
            ? env.Find(s.Constructors[0]) as Constructor
            : null;

    private void MustHaveType(Environment env, Expr e, Expr type)
    {
        Checker checker = new(_run, env, []);
        if (!checker.Equal(checker.Check(e), type))
        {
            throw new RefusedException("a literal, but the constants it stands for have other types than in Lean");
        }
    }

    /// <summary>Terms with every constant that a literal of this kind can stand for or become, whatever its value.</summary>
    public Expr[] StandsFor(Expr literal) => literal.Kind switch
    {
        ExprKind.Nat => [_t.Const(_nat)],
        ExprKind.Bytes => [_t.Const(_byteArray), BytesToArray([0])],
        _ => [_t.Const(_string), _t.App(_t.Const(StringOfList), ListOf("Char", "Char.ofNat", [0])), .. StandsFor(_t.Bytes([]))],
    };

    // ---------------------------------------------------------------- literals as constructors

    /// <summary>inductive.cpp, nat_lit_to_constructor.</summary>
    public Expr NatToConstructor(Environment env, Expr literal)
    {
        NatType(env);
        return literal.Number.IsZero ? _t.Const(Zero) : _t.App(_t.Const(Succ), _t.Nat(literal.Number - 1));
    }

    private Expr ListOf(string type, string make, IEnumerable<int> values)
    {
        Level zero = _t.Levels.Zero;
        Expr element = _t.Const(type), of = _t.Const(make);
        Expr cons = _t.App(_t.Const("List.cons", zero), element);
        return values.Reverse().Aggregate(
            _t.App(_t.Const("List.nil", zero), element),
            (list, value) => _t.App(cons, _t.App(of, _t.Nat(value)), list));
    }

    /// <summary>inductive.cpp up to 4.37, string_lit_to_constructor.</summary>
    public Expr StringToList(Environment env, Expr literal)
    {
        env.Get(StringOfList);
        return _t.App(_t.Const(StringOfList), ListOf("Char", "Char.ofNat", literal.Text.EnumerateRunes().Select(r => r.Value)));
    }

    /// <summary>inductive.cpp, byte_array_lit_data.</summary>
    private Expr BytesToArray(byte[] bytes) =>
        _t.App(_t.App(_t.Const("Array.mk", _t.Levels.Zero), _t.Const("UInt8")), ListOf("UInt8", "UInt8.ofNat", bytes.Select(b => (int)b)));

    /// <summary>type_checker.cpp, reduce_proj_core on literals. The proof in a string does not reduce.</summary>
    public Expr? LiteralField(Environment env, Name structure, int field, Expr literal)
    {
        if (field != 0 || structure != (literal.Kind == ExprKind.String ? _string : _byteArray))
        {
            return null;
        }

        BytesType(env);
        return literal.Kind == ExprKind.String ? _t.Bytes(Utf8.GetBytes(literal.Text)) : BytesToArray(literal.Bytes);
    }

    // ---------------------------------------------------------------- arithmetic

    /// <summary>The operation of this name, if the file's definition gives the same results.</summary>
    public Operation? Operation(Environment env, Name name, int arity)
    {
        if (!_operations.TryGetValue(name, out (string Name, Operation Operation) known) || known.Operation.Arity != arity)
        {
            return null;
        }

        if (!_verified.TryGetValue(name, out bool verified))
        {
            if (env.Find(name) is null)
            {
                return null;
            }

            verified = Verify(env, known.Name, known.Operation);
            _verified.Add(name, verified);
        }

        return verified ? known.Operation : null;
    }

    private bool Verify(Environment env, string name, Operation operation)
    {
        if (!HasNat(env) || (operation.Needs is string other && Operation(env, _t.Names.Of(other), 2) is null))
        {
            return false;
        }

        if (Equations(name) is not (Expr, Expr)[] equations)
        {
            return Fingerprint.IsLeans(env, name, _t.Names);
        }

        // Without arithmetic on numerals, or an operation would vouch for itself.
        Checker checker = new(_run, env, [], native: false);
        Expr nat = _t.Const(_nat);
        try
        {
            return equations.All(e =>
            {
                Expr left = checker.Check(e.Item1), right = checker.Check(e.Item2);
                return left == right && (left == nat || left == _t.Const("Bool")) && checker.Equal(e.Item1, e.Item2);
            });
        }
        catch (RefusedException)
        {
            return false;
        }
    }

    /// <summary>
    /// Equations for all numbers a and b that fix the results of an operation, by induction. They
    /// have to hold by definition, with variables for a and b.
    /// </summary>
    private (Expr, Expr)[]? Equations(string name)
    {
        Expr nat = _t.Const(_nat), a = _t.FVar(nat), b = _t.FVar(nat), zero = _t.Nat(0), one = _t.Nat(1), two = _t.Nat(2);
        Expr yes = _t.Const(True), no = _t.Const(False);
        return name switch
        {
            "Nat.add" => [(F(a, zero), a), (F(a, S(b)), S(F(a, b)))],
            "Nat.sub" => [(F(a, zero), a), (F(a, S(b)), G("Nat.pred", F(a, b))),
                (G("Nat.pred", zero), zero), (G("Nat.pred", S(a)), a)],
            "Nat.mul" => [(F(a, zero), zero), (F(a, S(b)), G("Nat.add", F(a, b), a))],
            "Nat.pow" => [(F(a, zero), one), (F(a, S(b)), G("Nat.mul", F(a, b), a))],
            "Nat.beq" => [(F(zero, zero), yes), (F(zero, S(b)), no), (F(S(a), zero), no), (F(S(a), S(b)), F(a, b))],
            "Nat.ble" => [(F(zero, zero), yes), (F(zero, S(b)), yes), (F(S(a), zero), no), (F(S(a), S(b)), F(a, b))],
            "Nat.shiftLeft" => [(F(a, zero), a), (F(a, S(b)), F(G("Nat.mul", two, a), b))],
            "Nat.shiftRight" => [(F(a, zero), a), (F(a, S(b)), G("Nat.div", F(a, b), two))],
            _ => null,
        };

        Expr F(Expr x, Expr y) => G(name, x, y);

        Expr S(Expr x) => _t.App(_t.Const(Succ), x);

        Expr G(string f, params Expr[] x) => _t.App(_t.Const(f), x);
    }
}
