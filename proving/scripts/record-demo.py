#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Runs the example of docs/first-proof.md and draws what it printed as docs/demo-csharp.svg.

  python3 proving/scripts/record-demo.py [--out docs/demo-csharp.svg]

Needs the .NET 11 SDK, elan, and on the PATH the diesis that proving/scripts/pack.sh packs. The code is
the one of the page, and the text is what the commands printed. Long lines are wrapped.
"""
import argparse
import importlib.util
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLAIM = "bin/Release/net11.0/Cash.Tests.dll Cash.Tests.RoundingTests.IsNearest \\\n    --out Proofs"
COMMANDS = [
    "cat ../Cash/Rounding.cs",
    "dotnet test -c Release | tail -1    # tries two billion amounts",
    "diesis --propose " + CLAIM,
    "diesis --propose " + CLAIM + " --given \"-2147483645 <= cents\" | grep -E 'every|PROVED'",
]
LABEL = ("A C# method whose test tries two billion amounts and passes. Diesis finds the amount for which it is wrong, "
         "int.MinValue, and proves it right for every amount from -2147483645 on.")


def drawing():
    spec = importlib.util.spec_from_file_location("record_demo", ROOT / "scripts/record-demo.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def colour_of(line):
    word = line.split()[0] if line.split() else ""
    return "bad" if word == "NO:" else "good" if word in ("PROVED", "Passed!") else "output"


def record(folder):
    def run(*command):
        subprocess.run(command, cwd=folder, check=True, capture_output=True)

    page = (ROOT / "proving/docs/first-proof.md").read_text(encoding="utf-8")
    method, test = re.findall(r"^```csharp\n(.*?)^```$", page, re.M | re.S)[:2]
    (folder / "global.json").write_bytes((ROOT / "global.json").read_bytes())
    run("dotnet", "new", "classlib", "-f", "net11.0", "-o", "Cash")
    run("dotnet", "new", "xunit", "-f", "net11.0", "-o", "Cash.Tests")
    run("dotnet", "add", "Cash.Tests", "reference", "Cash")
    (folder / "Cash/Class1.cs").unlink()
    (folder / "Cash.Tests/UnitTest1.cs").unlink()
    (folder / "Cash/Rounding.cs").write_text(
        "namespace Cash;\npublic static class Rounding\n{\n" + re.sub("^(?=.)", "    ", method, flags=re.M) + "}\n", encoding="utf-8")
    (folder / "Cash.Tests/RoundingTests.cs").write_text(
        "using Xunit;\nnamespace Cash.Tests;\npublic class RoundingTests\n{\n" + test + "}\n", encoding="utf-8")
    scene = []
    for command in COMMANDS:
        result = subprocess.run(["bash", "-c", command], cwd=folder / "Cash.Tests", capture_output=True, text=True,
                                env={**os.environ, "DOTNET_CLI_UI_LANGUAGE": "en"})
        if not result.stdout.strip():  # what goes to stderr is only that Lean is at work
            raise SystemExit(f"{command}\n{result.stdout}{result.stderr}")
        scene.append((command, result.stdout.rstrip("\n").split("\n")))
    if not (scene[1][1][0].startswith("Passed!") and any("NO:" in x for x in scene[2][1]) and any("PROVED" in x for x in scene[3][1])):
        raise SystemExit(f"Not what the page says: {scene}")
    return scene


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=ROOT / "docs/demo-csharp.svg")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        scene = record(Path(folder))
    for command, printed in scene:
        print("$ " + command, *printed, sep="\n")
    picture, seconds = drawing().draw(scene, LABEL, colour_of)
    options.out.write_text(picture, encoding="utf-8")
    print(f"\n{options.out}: {len(picture):,} characters, {seconds:.0f} s")


if __name__ == "__main__":
    main()
