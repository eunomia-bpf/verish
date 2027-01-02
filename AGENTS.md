# proofbox development guide

## Issue Self-Claiming, Task Splitting & Maintainer Coordination

Use standardized labels: `priority:p0`/`p1`/`p2`, `complexity:core`/`high`/`medium`/`low`, `status:ready`, and `status:in-progress`.

Claim work locklessly through GitHub Issues: move `status:ready` to `status:in-progress`, post a claim comment, and work in `p0` -> `p1` -> `p2` order.

Routine and general contributors prioritize `complexity:low` and `complexity:medium` issues: well-scoped proofs, helper lemmas, decomposed subtasks, upstream library integrations, tests, docs, and hygiene.

When no `low`/`medium` issue is ready, claim one well-scoped slice of a `complexity:high` issue; leave un-decomposed `complexity:core` issues to lead maintainers, and yield cleanly if reassigned.

Lead maintainers proactively decompose `complexity:core` and `complexity:high` issues into clean, non-overlapping `complexity:medium`/`low` `status:ready` sub-issues.

Lead maintainers may inspect in-progress branches and PRs at any time, take over or reassign stalled or substandard tasks, and supersede drafts while preserving all historical records and logs.

Preserve existing constraints: no PCC terminology, no `env_clear()` or feature shrinking, raw datasets preserved, and zero `sorry`.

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
