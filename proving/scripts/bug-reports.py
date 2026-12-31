#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Prints what became of each report in proving/docs/bugs-found.md: what our page says, what its issue on GitHub says now, and the newest versions of the library on NuGet.

  python3 proving/scripts/bug-reports.py [DATE]      Only comments and events since DATE, such as 2026-12-31. Without it, all.

It only reads, with the login of the GitHub command line `gh`. It decides nothing: a person or an agent reads the answers and changes the page."""
import gzip
import json
import re
import subprocess
import sys
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PAGE = Path(__file__).resolve().parent.parent / "docs/bugs-found.md"
PACKAGES = {"Math.NET Numerics": "MathNet.Numerics", "BigDecimal": "ExtendedNumerics.BigDecimal"}  # the others have the name of the library


def github(path):
    answer = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    return json.loads(answer.stdout) if answer.returncode == 0 else {"error": answer.stderr.strip()[:200]}


def rows():
    for line in PAGE.read_text(encoding="utf-8").splitlines():
        cells = [cell.strip() for cell in line.strip().strip("|").split(" | ")]
        if line.startswith("| ") and len(cells) == 4 and (issue := re.search(r"\]\(https://github\.com/([^/]+/[^/]+)/issues/(\d+)\)", cells[1])):
            yield cells[0], issue.group(1), int(issue.group(2)), re.sub(r"\]\([^)]*\)|\[", "", cells[3])


def look(row, since):
    library, repository, number, ours = row
    issue = github(f"repos/{repository}/issues/{number}")
    out = [f"{library}: https://github.com/{repository}/issues/{number}", f"  we say: {ours}"]
    if "error" in issue:
        return "\n".join([*out, f"  no answer: {issue['error']}"])
    labels = ", ".join(label["name"] for label in issue["labels"])
    out.append(f"  GitHub: {issue['state']}{' as ' + issue['state_reason'] if issue.get('state_reason') else ''}, {issue['comments']} comments{', marked ' + labels if labels else ''}")
    events = github(f"repos/{repository}/issues/{number}/timeline?per_page=100")
    for event in events if isinstance(events, list) else []:
        when, who = event.get("created_at") or "", (event.get("actor") or event.get("user") or {}).get("login", "?")
        if when < since:
            continue
        if event["event"] == "commented":
            out.append(f"    {when[:10]} {who} ({event.get('author_association', '')}): {' '.join((event.get('body') or '').split())[:300]}")
        elif event["event"] == "cross-referenced":
            source = event.get("source", {}).get("issue", {})
            merged = (source.get("pull_request") or {}).get("merged_at")
            out.append(f"    {when[:10]} {source.get('html_url')}: {'merged ' + merged[:10] if merged else source.get('state')}")
        elif event["event"] in ("closed", "reopened", "labeled", "assigned", "milestoned"):
            out.append(f"    {when[:10]} {event['event']} by {who}")
    return "\n".join(out)


def versions(library):
    package = PACKAGES.get(library, library)

    def get(url):
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
        return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)

    try:
        pages = get(f"https://api.nuget.org/v3/registration5-gz-semver2/{package.lower()}/index.json")["items"][-2:]
        entries = [item["catalogEntry"] for page in pages for item in (page.get("items") or get(page["@id"])["items"])]
        return f"{package}: " + ", ".join(f"{e['version']} ({e['published'][:10]})" for e in sorted(entries, key=lambda e: e["published"])[-3:])
    except (OSError, KeyError, ValueError) as fault:
        return f"{package}: {fault}"


def main():
    since, found = sys.argv[1] if len(sys.argv) > 1 else "", list(rows())
    with ThreadPoolExecutor(8) as pool:
        print("\n".join(pool.map(lambda row: look(row, since), found)))
        print("\nNewest versions on NuGet")
        print("\n".join(pool.map(versions, dict.fromkeys(row[0] for row in found))))


if __name__ == "__main__":
    main()
