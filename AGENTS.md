# proofbox development guide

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

Run commands from the checkout root on Linux. Use stable Rust with Clippy
and rustfmt, Python 3.11+, a C11 compiler, Make and elan. Lake selects the
pinned toolchain in each package. Install strace for process observations.

## Build and test

```sh
cargo build
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo clippy --workspace --release -- -D warnings
cargo test --offline
python3 -m unittest discover -s benchmarks/scripts
python3 -m unittest discover -s .github/scripts
python3 .github/scripts/check_rust_style.py --self-test
python3 tests/checks/check_lines.py
python3 tests/checks/check_proofs.py verification
make -C tools/c-filter test verify
python3 benchmarks/scripts/check_reports.py \
  --proofbox "${CARGO_TARGET_DIR:-target}/debug/proofbox" \
  --checker verification/.lake/build/bin/proofbox-check --check-execution
```

The line report counts physical and nonblank Rust lines in source and tests.
Use the counts to review growth and split unrelated responsibilities.
The report sets no numerical cap. Workspace lints deny unsafe code and
unchecked unwraps. Keep build products and local evidence out of commits.

## Task granularity

Reminder, not a hard gate: keep tasks cohesive and deliver complete
vertical slices — frontend, semantics, proofs and tests together in
one PR — rather than over-splitting work into one-flag-at-a-time
patches. Split only where responsibilities genuinely differ.

## Proof and execution boundaries

Treat unsupported behavior as opaque. Changes to the frontend, checker or
runtime need a matching positive case and a refusal case. Keep the live
environment intact and compare the snapshot before launching native code.
Document assumptions in [the trust base](docs/trustbase.md).

The main build audits the listed theorems. For the full module audit and
its deliberately failing fixture, run

```sh
(
  cd verification
  lake exe verish-axioms Verish
  lake exe verish-axioms --expect-violation Verish.Audit.AxiomSelftest
)
```

Production proofs allow only `propext`, `Classical.choice` and `Quot.sound`.
Keep deliberate negative fixtures outside the imported proof root. The C
verification target checks its own module, source and negative fixture.

## Submission

Follow [CONTRIBUTING.md](CONTRIBUTING.md) for sign-off and PR formatting.
Cite a real requirement with its verbatim blockquote. Include test commands,
unverified cases and any changes in trust. Keep replay totals separate
from native observations. Vendor compatible proof sources directly with
their original headers, SPDX identifiers, licenses and [NOTICE](NOTICE)
entries. Keep all Lake manifests free of external packages.
