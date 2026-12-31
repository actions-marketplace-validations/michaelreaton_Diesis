#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Writes what the comparison of compiled code with a proof rests on, and the exports for its tests:
#
#   dotnet build proving/Diesis.Proving.slnx -c Release -p:LeanVersion=VERSION
#   bash proving/scripts/compiled-code-library.sh VERSION TOOLCHAIN...
#
# Each TOOLCHAIN is the folder of one Lean version (with bin/lean and bin/leanexport), and VERSION is any that Diesis is
# built for. The table is computed by the build for each version, and that for 4.36.0 has 4.35.0 too. The script writes
#   proving/Diesis.Proving/library-pins.txt     the fingerprint of every constant that a model can have
#   proving/Diesis.Proving/library-names.txt.gz the names of Lean's own definitions
#   proving/fixtures/                                the exports with which the tests compare the table,
#                                                    the rules of the translator and the claims of the tests
#   proving/scripts/compiled-code/Samples.lean       the models of the methods in proving/samples
# What the two tables say about other versions stays. Build and test again afterwards.
set -euo pipefail
if (( $# < 2 )); then sed -n '5,17p' "$0" >&2; exit 64; fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."
build="$1"; shift
here="$PWD/Diesis.Proving"
sources="$PWD/scripts/compiled-code"
fixtures="$PWD/fixtures"
mkdir -p "$fixtures"
if [[ "$build" != "-" ]]; then
    dotnet build Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release -p:LeanVersion="$build" --nologo -v:q
    DIESIS_SAMPLE_MODELS="$sources/Samples.lean" dotnet test Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release -p:LeanVersion="$build" --no-build \
        --filter 'FullyQualifiedName~CompiledCodeTests.Lean_reads_the_text_of_each_model'
fi
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT

export_of() { # MODULE FILE NAME...
    local module="$1" file="$2"; shift 2
    leanexport "$module" -- "$@" | gzip -9n > "$work/$file.partial"
    mv "$work/$file.partial" "$fixtures/$file"
}
theorems() { sed -nE "s/^theorem (([A-Za-z_]+\.)?[A-Za-z0-9_]+).*/$2\1/p" "$1"; }

one() {
    local toolchain="$1" folder version
    version="$("$toolchain/bin/lean" --version | sed -E 's/.*version ([^,]+),.*/\1/')"
    folder="$work/$version"
    mkdir "$folder"
    cp "$here"/*.lean "$sources"/*.lean "$folder"
    cd "$folder"
    export PATH="$toolchain/bin:$PATH" LEAN_PATH="$folder"
    lean -o Dotnet.olean Dotnet.lean
    lean -o DotnetProofs.olean DotnetProofs.lean
    lean -o DotnetPatterns.olean DotnetPatterns.lean
    lean -o DotnetDecimal.olean DotnetDecimal.lean
    lean -o DotnetBits.olean DotnetBits.lean
    lean -o DotnetNumbers.olean DotnetNumbers.lean
    lean -o DotnetWalk.olean DotnetWalk.lean
    lean LeanNames.lean
    local words
    mapfile -t words < "$fixtures/vocabulary.txt"
    export_of DotnetPatterns "library-$version.ndjson.gz" "${words[@]}" $(sed -nE 's/^def ([A-Za-z]+).*/Dotnet.\1/p' DotnetPatterns.lean)
    # The build for 4.36.0 reads the exports of 4.35.0 too, and its tests have those of 4.36.0.
    if [[ "$version" != 4.35.0 ]]; then
        # Nothing is exported from these. They say what the tactics can and cannot do.
        lean Numbers.lean
        lean Bits.lean
        lean Loops.lean
        lean Recursions.lean
        lean Walk.lean
        lean -o Rules.olean Rules.lean
        export_of Rules "rules-$version.ndjson.gz" $(theorems Rules.lean "")
        mkdir samples
        cp Samples.lean samples/Compiled.lean
        cp Dotnet.olean samples
        (cd samples && LEAN_PATH="$folder/samples" && lean -o Compiled.olean Compiled.lean \
            && export_of Compiled "samples-$version.ndjson.gz" $(sed -nE 's/^(def|structure) ([^ ]+).*/\2/p' Compiled.lean))
        lean -o Compiled.olean Compiled.lean
        lean -o Claims.olean Claims.lean
        export_of Claims "claims-$version.ndjson.gz" $(theorems Claims.lean Claims.) Claims.anything
        mkdir other
        cp Compiled.lean Other.lean other
        cd other
        export LEAN_PATH="$folder/other"
        # Without its theorems, which are not true of another `bind`.
        awk 'BEGIN { RS = ""; ORS = "\n\n" } !/(^|\n)(@\[simp\] )?theorem /' ../Dotnet.lean \
            | sed 's/| \.throws e => \.throws e/| .throws _ => .unfinished/' > Dotnet.lean
        lean -o Dotnet.olean Dotnet.lean
        lean -o Compiled.olean Compiled.lean
        lean -o Other.olean Other.lean
        export_of Other "other-library-$version.ndjson.gz" Claims.guarded_throws
    fi
    echo "Lean $version"
}
# Two at a time: each loads the whole of Lean.
status=0
while (( $# > 0 )); do
    ( one "$1" ) & first=$!
    if (( $# > 1 )); then ( one "$2" ) & second=$!; shift 2; wait "$second" || status=1; else shift; fi
    wait "$first" || status=1
done
(( status == 0 ))

names="$here/library-names.txt.gz"
{ cat "$work"/*/names.txt; [[ ! -e "$names" ]] || gzip -dc "$names"; } | LC_ALL=C sort -u | gzip -9n > "$work/names.gz"
mv "$work/names.gz" "$names"
if [[ -e "Diesis.Proving.Tests/Diesis.Proving.Tests.csproj" && "$build" != "-" ]]; then
    for folder in "$work"/*/names.txt; do
        version="$(basename "$(dirname "$folder")")"
        if [[ "$version" == 4.35.0 ]]; then version=4.36.0; fi
        dotnet build Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release -p:LeanVersion="$version" --nologo -v:q
        DIESIS_LIBRARY_TABLE="$here/library-pins.txt" dotnet test Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release -p:LeanVersion="$version" --no-build \
            --filter 'FullyQualifiedName~CodeProofsTests.The_table_has_what_each_version_of_Lean_makes_of_the_library'
    done
fi
