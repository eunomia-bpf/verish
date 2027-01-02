# Contributing to proofbox

## Pinned: Two-Tier Model Routing, Issue Self-Claiming & Task Splitting

The full record of the project directives is in
[docs/user-instruction.md](docs/user-instruction.md). The
primary / strong model vs local / smaller model routing
distinction there is pinned and preserved.

Use standardized labels: `priority:p0`/`p1`/`p2`,
`complexity:core`/`high`/`medium`/`low`, `status:ready`, and
`status:in-progress`.

**Primary / strong models** own the complex and core work:
`complexity:core` and `complexity:high` issues. They proactively
decompose `complexity:high` issues into smaller,
non-overlapping `complexity:medium`/`low` `status:ready`
sub-issues, and hold full authority to inspect local-model
outputs and PRs at any time, preempt or take over tasks, or
terminate stalled or low-quality local runs — preserving all
session logs and historical records.

**Local / smaller models** own `complexity:low` and
`complexity:medium` tasks — explicitly including simple and
well-scoped proofs, decomposed subtasks, upstream library
integrations and wiring, parsers, tests, CI, and doc/issue
hygiene. When no `low`/`medium` issue is ready, they may claim
one well-scoped slice of a `complexity:high` issue as an
anti-starvation fallback, leaving un-decomposed
`complexity:core` issues to primary / strong models and
yielding cleanly if preempted.

Claim work locklessly through GitHub Issues: move
`status:ready` to `status:in-progress`, post a claim comment,
and work in `p0` -> `p1` -> `p2` order.

Preserve existing constraints: no PCC terminology, no
`env_clear()` or feature shrinking, raw H2-2026 traces and
datasets preserved, all persistent sessions and logs preserved,
and zero `sorry`.

Start with the smallest input and policy that show the change. Give the
expected and observed decisions. For language changes, include the emitted
IR, the effects that need coverage, a nearby unsupported case and whether
native execution is supported. Test that a refusal leaves output untouched.

Read the [code of conduct](CODE_OF_CONDUCT.md). Use the
[private reporting process](SECURITY.md) for sensitive findings.

## License and sign-off

Unless you explicitly state otherwise, any contribution you intentionally
submit for inclusion in proofbox is offered under the full
[Apache License, Version 2.0](LICENSE), without additional terms or
conditions, as provided by section 5. Any separate license agreement with
the licensor governing that contribution continues to apply. The license
includes the copyright grant in section 2, patent grant and termination
terms in section 3, redistribution conditions in section 4, and warranty
and liability terms in sections 7–9. Contributors retain their copyright.

Read the [Developer Certificate of Origin 1.1](https://developercertificate.org/).
Sign off each commit you are entitled to submit with `git commit -s`.
The resulting `Signed-off-by` line records your certification of origin
and permission to contribute under the indicated license. Your name,
email, sign-off and contribution become part of the public project record.

## Vendoring proof code

For compatible upstream proof code, copy the needed sources directly into
the package. Keep Lake dependencies empty, including in nested packages.
Review the license of every included component and its transitive sources.

- Preserve copyright, license and attribution headers. Use the applicable
  `SPDX-License-Identifier` for each file and keep the license text with it.
- Record the upstream URL, exact revision, included paths, modifications
  and required attributions in [NOTICE](NOTICE). Preserve upstream notices
  and mark modified files prominently.
- Explain why redistribution is compatible, how to reproduce the import,
  and which definitions or assumptions enter the proof. Run the proof and
  axiom checks after updating the sources.

## Pull requests

Use a focused feature branch. Run the [development checks](AGENTS.md) and
include the versions, results and any gaps. Document changes to the JSON
interface, policy and trust assumptions. Compare performance with the same
workload and build settings.

Begin the [template](.github/pull_request_template.md) with an ID from the
[requirements allowlist](docs/REQUIREMENTS_ALLOWLIST.md) on its own line,
then copy its entire blockquote, including additional paragraphs. Repeat
for each source. Put your interpretation in the description. To check the
completed body locally, run `python3 .github/scripts/check_pr_template.py body.md`.
