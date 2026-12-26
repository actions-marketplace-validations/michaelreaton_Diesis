# Security

Diesis says whether a proof is right. The worst fault it can have is to **accept something that is wrong**: a proof of a false
statement, an axiom that it does not name, or a C# method that it calls proved and that breaks its claim.

## Report such a fault in private

Use [Report a vulnerability](https://github.com/michaelreaton/Diesis/security/advisories/new). Only you and the maintainers see it. Please
send the smallest file or method that shows it, the version (`dotnet tool list --global`), and the command.

Everything else is an ordinary [issue](https://github.com/michaelreaton/Diesis/issues/new/choose): a right proof that is refused, a crash, a
check that does not end, a confusing message.

## Which versions get repairs

The newest release. Known wrong verdicts of older versions are in [the list of changes](docs/changes.md), and the
[differences from Lean's kernel](docs/design.md#3-the-checker) and [known gaps](docs/what-it-checks.md#known-gaps) are written down.

## Files you do not trust

A check reads a file as data and runs nothing from it. A large or hostile file can still use up time and memory, so give the check
[a process and limits of its own](docs/library.md). To *build* somebody's Lean project does run their code. See
[the GitHub Action](docs/github-action.md#if-you-do-not-trust-the-build).
