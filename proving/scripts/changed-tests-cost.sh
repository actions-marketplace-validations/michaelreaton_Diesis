#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# What `diesis --changed-tests` would have saved in the last pushes of a project, measured on your machine. For each push, oldest first, all tests run once and the command runs once, in alternating order.
#
#   bash changed-tests-cost.sh REPOSITORY TEST-PROJECT PUSHES FOLDER [--also NAME]...
#
#   REPOSITORY    an address or a folder that git can clone
#   TEST-PROJECT  the project file in it, such as tests/Shop.Tests/Shop.Tests.csproj
#   PUSHES        how many of the last commits of the first parent
#   FOLDER        a new folder for the clone and the results
#   --also NAME   what the results do not depend on, as the command names it
#
# This builds and runs the code of the project, so look at it first. The variables: DIESIS is the command (default: diesis), FRAMEWORK builds and tests one target, FILTER leaves tests out of both ways,
# BUILD is added to the build, and CPUS keeps everything on some processors, such as 0-3.
set -euo pipefail
if [ $# -lt 4 ]; then sed -n '5,18s/^# \{0,1\}//p' "$0"; exit 3; fi
repository=$1 project=$2 pushes=$3 folder=$4
shift 4
[ ! -e "$folder" ] || { echo "$folder is there already. Name a new folder." >&2; exit 3; }
mkdir -p "$folder"
folder=$(cd "$folder" && pwd)
read -ra diesis <<< "${DIESIS:-diesis}"
read -ra build <<< "${BUILD:-} ${FRAMEWORK:+-p:TargetFrameworks=$FRAMEWORK}"
on=()
[ -z "${CPUS:-}" ] || on=(taskset -c "$CPUS")
filter=() handed=()
[ -z "${FILTER:-}" ] || { filter=(--filter "$FILTER"); handed=(-- "${filter[@]}"); }
source=$folder/source results=$folder/results.tsv
git clone -q "$repository" "$source"

# The status and the seconds on the clock.
timed() {
  local log=$1 from to status=0
  shift
  from=$(date +%s%N)
  "${on[@]}" "$@" > "$log" 2>&1 || status=$?
  to=$(date +%s%N)
  echo "$status $(((to - from) / 1000000))"
}

seconds() { printf '%d.%d' $(($1 / 1000)) $(($1 % 1000 / 100)); }

tests() { grep -aoE 'Total: +[0-9]+' "$1" | grep -oE '[0-9]+' | tail -1 || echo 0; }

printf 'push\tbuild\tall tests\ttheir status\tof them ran\tthe command\tits status\n' | tee "$results"
turn=0 runs=0 all_sum=0 new_sum=0 counted=0
# Every build is made in the same folder, as on a build server: some test frameworks write the path of the source into the tests.
for push in $(git -C "$source" log --first-parent --format=%H -n "$pushes" | tac); do
  git -C "$source" checkout -q -f "$push"
  git -C "$source" clean -fdxq
  rm -f "$source/global.json"
  short=${push:0:10} logs=$folder/logs/${push:0:10}
  mkdir -p "$logs"
  read -r status built <<< "$(timed "$logs/build" dotnet build "$source/$project" -c Release -nodeReuse:false "${build[@]}")"
  if [ "$status" != 0 ]; then printf '%s\tdoes not build\n' "$short" | tee -a "$results"; continue; fi
  dll=$("${on[@]}" dotnet msbuild "$source/$project" -p:Configuration=Release "${build[@]}" ${FRAMEWORK:+"-p:TargetFramework=$FRAMEWORK"} -nodeReuse:false -getProperty:TargetPath)
  [ -f "$dll" ] || { echo "The build made no $dll. If the project has several targets, name one with FRAMEWORK, such as FRAMEWORK=net10.0." >&2; exit 3; }
  turn=$((turn + 1))
  ways=(all new)
  [ $((turn % 2)) = 1 ] || ways=(new all)
  for way in "${ways[@]}"; do
    if [ $way = all ]; then read -r all_status all <<< "$(timed "$logs/all" dotnet test "$dll" "${filter[@]}")"
    else read -r new_status new <<< "$(timed "$logs/new" "${diesis[@]}" --changed-tests "$dll" --kept "$folder/kept" "$@" "${handed[@]}")"; fi
  done
  printf '%s\t%s\t%s\t%s\t%s of %s\t%s\t%s\n' "$short" "$(seconds "$built")" "$(seconds "$all")" "$all_status" "$(tests "$logs/new")" "$(tests "$logs/all")" "$(seconds "$new")" "$new_status" | tee -a "$results"
  if [ "$(tests "$logs/all")" = 0 ] || [ "$new_status" = 3 ]; then echo "$short is not counted: $(tail -n 1 "$logs/$([ "$new_status" = 3 ] && echo new || echo all)")" | tee -a "$results"; continue; fi
  runs=$((runs + 1))
  # The first run has nothing to go by.
  if [ $runs -gt 1 ]; then all_sum=$((all_sum + all)) new_sum=$((new_sum + new)) counted=$((counted + 1)); fi
  if [ "$all_status" != 0 ] && [ "$new_status" = 0 ]; then echo "$short: a test fails, and the command did not see it. Its report is $logs/new." | tee -a "$results"; fi
done
[ $counted -gt 0 ] || exit 0
less=$((100 - (100 * new_sum / (all_sum > 0 ? all_sum : 1))))
if [ $less -ge 0 ]; then less="$less % less"; else less="$((-less)) % MORE, so it does not pay here"; fi
echo "In the $counted pushes after the first: $(seconds $all_sum) s for all tests, $(seconds $new_sum) s with the command, $less. The builds are not in this. The report of each run is in $folder/logs." | tee -a "$results"
