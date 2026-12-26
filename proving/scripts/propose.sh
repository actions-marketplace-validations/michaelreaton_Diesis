#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Runs `diesis --propose` with Lean, from old tests to checked proofs, and says what is not as it should be:
#
#   dotnet build proving/Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release
#   bash proving/scripts/propose.sh [FOLDER WITH Diesis.Proving.dll AND Diesis.Proving.Tests.dll]
#
# It needs elan. A false claim must never come out as proved, and what is said to be proved has to pass both kernels.
# The claims are in groups, each with a folder of its own, and four groups run at the same time.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export bin="${1:-$here/Diesis.Proving.Tests/bin/Release/net11.0}"
work="$(mktemp -d)"
export work
trap 'rm -rf -- "$work"' EXIT

try() { # WANTED ARGUMENTS...   a name that begins with a dot is one of the class Proposed
    local wanted="$1" said; shift
    set -- "${@/#./Proposed.}"
    said="$(dotnet "$bin/Diesis.Proving.dll" --propose "$bin/Diesis.Proving.Tests.dll" "${@/#Proposed/Diesis.Proving.Tests.Proposed}" --out "$work/$group/Proofs" 2>&1)" || true
    if grep -q "^  $wanted" <<< "$said"; then echo "ok: $wanted $*"; else echo "WRONG, wanted $wanted: $*"; echo "$said"; bad=1; fi
}

group() ( # NAME
    set -uo pipefail
    group="$1" bad=0 theorems=()
    mkdir -p "$work/$group"
    # The library is built once, by the first group.
    if [[ -d "$work/library" ]]; then cp -r "$work/library" "$work/$group/Proofs"; fi
    case "$group" in
        lambdas)
            try PROVED .OldRoundtrip
            try PROVED .Zigzag .Unzigzag --claim back
            try PROVED .Up8 .Up8Simple
            theorems=(OldRoundtrip_holds Zigzag_and_back Up8_same_as_Up8Simple)
            ;;
        limits)
            try PROVED .HasRoom --given '0 <= used <= capacity'
            try PROVED .Share --given '0 <= part <= whole && 1 <= whole'
            theorems=(HasRoom_holds Share_holds)
            ;;
        questions)
            try PROVED .OldEveryNumber
            try PROVED .OldDraws
            try PROVED .OldTank
            theorems=(OldEveryNumber_holds OldDraws_holds OldTank_holds)
            ;;
        running)
            try PROVED ProposedLoops.RunningTotal --claim first-part
            try PROVED ProposedLoops.Differences --claim first-part
            try PROVED ProposedLoops.Records --claim first-part
            theorems=(RunningTotal_of_first_part Differences_of_first_part Records_of_first_part)
            ;;
        windows)
            try PROVED ProposedLoops.Windows --claim first-part
            try PROVED ProposedLoops.MeansOfMeans --claim first-part
            try PROVED ProposedLoops.Gains --claim first-part
            theorems=(Windows_of_first_part MeansOfMeans_of_first_part Gains_of_first_part)
            ;;
        wrong)
            try NO .OldWrongRoundtrip
            try NO .Up8 .Up8ButOne
            try NO .HasRoom
            try NO .OldWrongDraws
            try NO .OldLeakyTank
            for name in Shares WithTheNext LaidFromTheEnd OtherForOneLength OneMore LastCorrected; do try NO "ProposedLoopsThatLookAhead.$name" --claim first-part; done
            # The search can miss the one input for which this is false. Then the proof must fail.
            try '\(NO\|OPEN\)' .Up8Simple .Up8Hidden
            ;;
    esac
    # Open ones are left out here, and that is said by the exit status.
    dotnet "$bin/Diesis.Proving.dll" --prove "$work/$group/Proofs" > "$work/$group/tests.txt" 2> "$work/$group/said.txt" || true
    for theorem in ${theorems[@]+"${theorems[@]}"}; do
        if grep -q "Theorem = \"$theorem\"" "$work/$group/tests.txt"; then echo "ok: both kernels accept $theorem"; else echo "WRONG: no test for $theorem"; bad=1; fi
    done
    if [[ "$group" == wrong ]] && grep -q "Theorem = " "$work/$group/tests.txt"; then echo "WRONG: a false claim became a test"; bad=1; fi
    (( bad == 0 )) || cat "$work/$group/said.txt"
    exit "$bad"
)
export -f try group

bash -c 'group lambdas'
mkdir "$work/library"
cp -r "$work/lambdas/Proofs/." "$work/library"
# Without the claims, which are those of the first group alone.
rm -rf -- "$work/library/Compiled.lean" "$work/library/.lake/diesis" "$work/library"/*_*.lean "$work/library/.lake/build/lib/lean"/Compiled.*
printf '%s\n' limits questions running windows wrong | xargs -P 4 -I{} bash -c 'group "$1" > "$work/$1.txt" 2>&1; status=$?; cat "$work/$1.txt"; exit "$status"' _ {}
