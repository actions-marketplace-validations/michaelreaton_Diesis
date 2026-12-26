#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# The proofs of this folder and Lean itself.
#
#   bash proving/kernel/lean.sh check [LeanVersion...]    reads the models from the kernel of today, compares them with Proofs/Compiled.lean, and lets Lean alone check the proofs about them
#   bash proving/kernel/lean.sh remake [LeanVersion...]   writes Proofs/Compiled.lean and Proofs/proofs-VERSION.ndjson.gz again, after a change of the methods or of the framework
#
# Without a version it is 4.36.0 for check, and all four for remake. It needs the .NET SDK and elan.
set -euo pipefail
mode="${1:-}"
if [[ $mode != check && $mode != remake ]]; then sed -n '5,10p' "$0" >&2; exit 64; fi
shift
versions=("$@")
if (( ${#versions[@]} == 0 )); then
    versions=(4.36.0)
    if [[ $mode == remake ]]; then versions+=(4.37.0 4.37.1 4.38.0-rc1); fi
fi
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT

one() {
    local v="$1" folder="$work/$1" program="$root/artifacts/lean-$1/bin/Diesis.Proving/release"
    if [[ $v == 4.36.0 ]]; then program="$root/proving/Diesis.Proving/bin/Release/net11.0"; fi
    dotnet build "$root/proving/Diesis.Proving" -c Release -p:LeanVersion="$v" --nologo -v:q
    mkdir "$folder"
    cp "$here"/Proofs/*.lean "$here"/Proofs/lakefile.toml "$here"/Proofs/lake-manifest.json "$folder/"
    echo "leanprover/lean4:v$v" > "$folder/lean-toolchain"
    dotnet "$program/Diesis.Proving.dll" --model "$program/Diesis.Core.dll" --out "$folder"
    if [[ $mode == check ]]; then
        cmp "$folder/Compiled.lean" "$here/Proofs/Compiled.lean"
        (cd "$folder" && lake build)
        echo "Lean $v has checked the proofs about the kernel of today."
    else
        dotnet "$program/Diesis.Proving.dll" --prove "$folder"
    fi
}
pids=()
for v in "${versions[@]}"; do (one "$v") > "$work/$v.log" 2>&1 & pids+=("$!"); done
failed=0
for i in "${!pids[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== Lean ${versions[$i]} (exit $status)"
    cat "$work/${versions[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi
if [[ $mode == remake ]]; then
    for v in "${versions[@]}"; do
        cp "$work/$v/proofs.ndjson.gz" "$here/Proofs/proofs-$v.ndjson.gz"
        cp "$work/$v"/{Compiled,Dotnet,DotnetProofs,DotnetPatterns,DotnetBits}.lean "$here/Proofs/"
    done
    echo "Now compare the statements and fingerprints above with ProofTests.cs. They change only if a theorem says something else."
fi
