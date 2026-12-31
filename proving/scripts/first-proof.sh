#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Does what docs/first-proof.md says, with its code and its commands, in a new directory and with packages alone. Needs elan.
# With a third argument the two projects are for that version of .NET, and the paths in the commands with them.
#
#   bash proving/scripts/first-proof.sh folder-with-packages fresh-directory [net10.0|net11.0]
set -euo pipefail
if (( $# < 2 || $# > 3 )) || [[ "${3-net11.0}" != net1[01].0 ]]; then sed -n '5,8p' "$0" >&2; exit 64; fi
feed="$(cd -- "$1" && pwd)"
page="$(cd "$(dirname "$0")/.." && pwd)/docs/first-proof.md"
sdk="$(cd "$(dirname "$0")/../.." && pwd)/global.json"
net="${3-net11.0}"
mkdir -- "$2"
cd "$2"
cp "$sdk" .
cat > nuget.config <<XML
<configuration>
  <packageSources><clear /><add key="local" value="$feed" /><add key="public" value="https://api.nuget.org/v3/index.json" /></packageSources>
  <packageSourceMapping>
    <packageSource key="local"><package pattern="Diesis*" /></packageSource>
    <packageSource key="public"><package pattern="*" /></packageSource>
  </packageSourceMapping>
</configuration>
XML
export NUGET_PACKAGES="$PWD/packages" PATH="$PWD/tools:$PATH" CI=
version="$(basename "$feed"/Diesis.Proving.[0-9]*.nupkg .nupkg)"; version="${version#Diesis.Proving.}"

# block LANGUAGE N: the Nth block of code in this language on the page. doc PATTERN: the one command on the page that begins so, without its comment.
block() { awk -v language="$1" -v wanted="$2" '$0 == "```" language { if (++n == wanted) { on = 1; next } } /^```$/ { on = 0 } on' "$page"; }
doc() {
    local found
    found="$(grep -E "^$1" "$page" | sed "s/ *#.*//; s:/net11.0/:/$net/:" | sort -u)"
    if [[ -z "$found" || "$found" == *$'\n'* ]]; then echo "The page has not one command $1: $found" >&2; exit 1; fi
    echo "\$ $found"
    eval "$found"
}
# fails TEXT COMMAND...: it has to fail and to say this
fails() {
    local text="$1"; shift
    if "$@" > output.txt 2>&1; then cat output.txt; echo "This was to fail: $*" >&2; exit 1; fi
    grep -qF -- "$text" output.txt || { cat output.txt; echo "Without the words: $text" >&2; exit 1; }
}

dotnet new classlib -f "$net" -o Cash > /dev/null
dotnet new xunit -f "$net" -o Cash.Tests > /dev/null
dotnet add Cash.Tests reference Cash > /dev/null
rm Cash/Class1.cs Cash.Tests/UnitTest1.cs
{ echo 'namespace Cash; public static class Rounding {'; block csharp 1; echo '}'; } > Cash/Rounding.cs
dotnet tool install Diesis --version "$version" --tool-path tools > /dev/null
dotnet add Cash.Tests package Diesis.Proving --version "$version" > /dev/null

{ echo 'using Xunit; namespace Cash.Tests; public class RoundingTests {'; block csharp 2; echo '}'; } > Cash.Tests/RoundingTests.cs
doc 'dotnet build Cash.Tests '
if doc 'diesis --propose .*IsNearest --out' > output.txt; then echo "A false claim was not refused." >&2; exit 1; fi
diff <(sed 1d output.txt) <(block text 1)
if [[ -e Cash.Tests/Proofs/IsNearest_holds.lean ]]; then echo "A proof of a false claim." >&2; exit 1; fi
doc 'diesis --propose .*--given' | tee output.txt
grep -q '^  PROVED .*IsNearest_holds in Cash.Tests/Proofs/IsNearest_holds.lean' output.txt

test_from() { # what the command has printed, as the page says to paste it. The old test gets less to do.
    { echo 'using Diesis.Proving; using Xunit; namespace Cash.Tests; public class RoundingTests {'; sed 's/OldTest()/Every_amount_is_rounded_to_the_nearest_five_cents()/' claims.txt
      block csharp 2 | sed 's/^\[Fact\]//; s/public void/private void/; s/1_000_000_000/1_000_000/g'; echo '}'; } > Cash.Tests/RoundingTests.cs
}
doc 'diesis --prove Cash.Tests/Proofs$' | tee claims.txt
sed -i '/^\$/d' claims.txt
# The page shows the test as it is printed, but for the fingerprint and the name of the old test.
diff <(block csharp 3 | sed '/^using/d; /^$/d; /Fingerprint/d; /Otherwise/d; /AboutTypes/d') <(sed '/^\/\//d; /^$/d; /Fingerprint/d; /Otherwise/d; /AboutTypes/d' claims.txt)
test_from
doc 'dotnet test Cash.Tests' | tee proved.txt
if grep 'NOT PROVED' proved.txt; then exit 1; fi
# In NUnit and MSTest only the attribute is another one, as the page shows.
diff <(block csharp 4) <(block csharp 5 | sed 's/^\[TestMethod\]$/[Test]/')

# Somebody writes the same in another way.
sed -i 's/rest <= 2/rest < 3/' Cash/Rounding.cs
dotnet test Cash.Tests | tee changed.txt
grep -qF 'warning DIESIS001: NOT PROVED: IsNearest_holds is not proved for this code, and the old test ran instead' changed.txt
fails 'this is a build server (CI is set)' env CI=true dotnet test Cash.Tests
doc 'dotnet build Cash.Tests '
doc 'diesis --model .*--out Cash.Tests/Proofs  '
doc 'diesis --prove Cash.Tests/Proofs$' > claims.txt
CI=true dotnet test Cash.Tests

# The second method, whose proof is left open: it is named, and the first one stays.
{ echo 'namespace Cash; public static class Till {'; block csharp 6; echo '}'; } > Cash/Till.cs
doc 'dotnet build Cash.Tests '
doc 'diesis --model .*TillProofs'
fails 'Cash.Till.CountAbove_is_right is not finished' diesis --prove Cash.Tests/Proofs
grep -qF 'IsNearest_holds' output.txt
{ printf 'import Compiled\nimport DotnetPatterns\nopen Dotnet\n'; block lean 1; } > Cash.Tests/Proofs/TillProofs.lean
diesis --prove Cash.Tests/Proofs > claims.txt
[[ "$(grep -c '^\[Fact\]' claims.txt)" == 2 ]]

# A theorem that names the model only by way of a definition gets no test, and that is said.
{ printf 'import Compiled\nimport IsNearest_holds\n'; echo 'def nearest := @Compiled.Cash.Rounding.ToNickel'; echo 'theorem nearest_is_itself : nearest = nearest := rfl'; } > Cash.Tests/Proofs/MoreProofs.lean
diesis --prove Cash.Tests/Proofs 2> said.txt > claims.txt
grep -qF 'nearest_is_itself is not counted: its statement names no model itself, only nearest, which leads to one' said.txt
[[ "$(grep -c '^\[Fact\]' claims.txt)" == 2 ]]
echo "The page does what it says."
