#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# What a check costs on a build server: the old tests of the Shop example, its proofs, and its proofs when the server keeps the answer of the second kernel.
#
#   proving/scripts/ci-cost.sh [TURNS]
#
# Each way is a whole `dotnet test --no-build`, started TURNS times (5 without a number) in alternating order, with CI=true. The table has the medians, and how far the turns lie apart. It needs
# Linux, the .NET 11 SDK and GNU time, writes to a new folder under TMPDIR, and takes away nothing. To see what a small build server would take, start it under `taskset -c 0-3`.
#
# The old tests try up to five million inputs each. That number was chosen by us: with half as many they take half as long. A suite of your own has other numbers.
set -euo pipefail
turns=${1:-5}
here=$(cd "$(dirname "$0")/../example" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/diesis-ci-cost.XXXXXX")
export DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1 CI=true

# The old tests alone, as they stood before there were proofs: one test for each method of ManyInputs.
mkdir "$work/Shop.OldTests"
cp "$here/../../global.json" "$work"
cat > "$work/Shop.OldTests/Shop.OldTests.csproj" <<XML
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net11.0</TargetFramework>
    <Nullable>enable</Nullable>
    <IsPackable>false</IsPackable>
  </PropertyGroup>
  <ItemGroup>
    <PackageReference Include="Microsoft.NET.Test.Sdk" Version="$(sed -n 's/.*Include="Microsoft.NET.Test.Sdk" Version="\([^"]*\)".*/\1/p' "$here/Shop.Tests/Shop.Tests.csproj")" />
    <PackageReference Include="xunit" Version="$(sed -n 's/.*Include="xunit" Version="\([^"]*\)".*/\1/p' "$here/Shop.Tests/Shop.Tests.csproj")" />
    <PackageReference Include="xunit.runner.visualstudio" Version="$(sed -n 's/.*Include="xunit.runner.visualstudio" Version="\([^"]*\)".*/\1/p' "$here/Shop.Tests/Shop.Tests.csproj")" />
    <Compile Include="$here/Shop.Tests/ManyInputs.cs" />
    <ProjectReference Include="$here/Shop/Shop.csproj" />
  </ItemGroup>
</Project>
XML
{
  echo 'namespace Shop.Tests; public class OldTests {'
  sed -n 's/^    public static void \([A-Za-z]*\)().*/    [Xunit.Fact] public void \1() => ManyInputs.\1();/p' "$here/Shop.Tests/ManyInputs.cs"
  echo '}'
} > "$work/Shop.OldTests/OldTests.cs"

echo "Building, in $work"
dotnet build "$here/Shop.Tests" -c Release -v:q
dotnet build "$work/Shop.OldTests" -c Release -v:q

times=$work/times.tsv
one() { # NAME PROJECT
  local start end
  start=$(date +%s%N)
  /usr/bin/env time -f '%U %S' -o "$work/cpu" dotnet test "$2" -c Release --no-build > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
  end=$(date +%s%N)
  printf '%s\t%s\t%s\t%s\n' "$1" $(((end - start) / 1000000)) "$(awk '{printf "%d", ($1 + $2) * 1000}' "$work/cpu")" "$(grep -oE 'Passed: +[0-9]+' "$work/log" | tr -s ' ')" >> "$times"
}
old() { one old "$work/Shop.OldTests"; }
proofs() { one proofs "$here/Shop.Tests"; }
kept() { DIESIS_SECOND_KERNEL_RECORDS="$work/kept" one kept "$here/Shop.Tests"; }

mkdir "$work/kept"
kept && mv "$times" "$work/first.tsv" # This run fills the folder, as the first one after a change of the proofs does.
for ((i = 1; i <= turns; i++)); do
  if ((i % 2)); then old; proofs; kept; else kept; proofs; old; fi
  echo "turn $i of $turns"
done

median() { sort -n | awk '{ v[NR] = $1 } END { printf "%.1f", (v[int((NR + 1) / 2)] + v[int((NR + 2) / 2)]) / 2000 }'; }
row() { # NAME TEXT
  local wall
  wall=$(awk -v n="$1" -F'\t' '$1 == n { print $2 }' "$times")
  printf '%-58s %7s s  %7s s   (%s)\n' "$2" "$(median <<< "$wall")" "$(awk -v n="$1" -F'\t' '$1 == n { print $3 }' "$times" | median)" \
    "$(sort -n <<< "$wall" | sed -n '1p;$p' | awk '{ printf "%s%.1f", (NR > 1 ? " to " : ""), $1 / 1000 }')"
}
printf '\n%-58s %9s  %9s\n' "median of $turns turns, load $(cut -d' ' -f1 /proc/loadavg 2>/dev/null || echo unknown)" clock processor
row old "the old tests"
row proofs "the proofs, both kernels in every run"
row kept "the proofs, with the kept answer of the second kernel"
awk -F'\t' '{ printf "%-58s %7.1f s  %7.1f s\n", "the first run that keeps the answer", $2 / 1000, $3 / 1000 }' "$work/first.tsv"
echo "All turns are in $times."
