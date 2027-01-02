# User Instructions — proofbox

This file is the public, confidentiality-scrubbed record of the core
project directives for proofbox. It names no vendor, model, agent,
tool, or person. Routing is expressed only in generic terms:
**primary / strong models** and **local / smaller models**.

## Core objective: complete formal verification

The goal is complete formal verification of the full, generic
semantics of shell, operating-system, and Python programs — the
semantics themselves, modeled once and generally, not a collection
of per-command special cases.

- No ad-hoc per-command hacks: do not special-case individual
  commands or inputs where a generic semantic rule applies.
- No PCC terminology anywhere in the project.
- No `env_clear()` and no feature shrinking: do not clear the
  environment to make verification easier, and do not drop or
  weaken supported features to reduce the work.
- Preserve all raw H2-2026 traces and datasets. Raw job and run
  outputs, results, measurements, captures, recordings, logs, and
  evidence stay; they are never deleted.
- Preserve all persistent sessions and logs. Session records and
  logs are retained so that any work, including work that is later
  preempted or superseded, remains inspectable.
- Production proofs carry no `sorry` and no admitted gaps.

## Issue labels and lockless self-claiming

Work is tracked with standardized labels:

- Priority: `priority:p0`, `priority:p1`, `priority:p2`.
- Complexity: `complexity:core`, `complexity:high`,
  `complexity:medium`, `complexity:low`.
- Status: `status:ready`, `status:in-progress`.

Claim work locklessly and autonomously through issues: move an
issue from `status:ready` to `status:in-progress`, post a claim
comment, and work in `p0` -> `p1` -> `p2` order. No permission,
slot, or window is requested from anyone before starting.

## Two-tier model routing

Routing is by complexity, and the distinction between the two
tiers is explicit and preserved:

### Primary / strong models

- Own the complex and core work: `complexity:core` and
  `complexity:high` issues.
- Proactively decompose `complexity:high` issues into smaller,
  clean, non-overlapping `complexity:medium` / `complexity:low`
  sub-issues labeled `status:ready`, so that lower-complexity work
  is always available.
- Hold full authority to inspect local-model outputs and pull
  requests at any time, to preempt or take over tasks, and to
  terminate stalled or low-quality local runs. Preemption and
  takeover preserve all session logs and historical records; they
  never delete evidence.

### Local / smaller models

- Own `complexity:low` and `complexity:medium` tasks, explicitly
  including: simple and well-scoped proofs, decomposed subtasks,
  upstream library integrations and wiring, parsers, tests, CI,
  and documentation and issue hygiene.
- Anti-starvation fallback: when no `complexity:low` or
  `complexity:medium` issue is `status:ready`, a local / smaller
  model may claim one well-scoped slice of a `complexity:high`
  issue. Leave un-decomposed `complexity:core` issues to primary /
  strong models, and yield cleanly if preempted.

## Upstream-first reuse

Prefer existing, compatible-license upstream libraries and code
over reinventing wheels. When reusing upstream code, keep its
copyright, license, and attribution headers, record the upstream
source, revision, included paths, and any modifications, and
verify that redistribution is license-compatible. Write new code
only where no suitable compatible upstream exists.

## Continuous full velocity

Work proceeds at continuous full velocity. There are no
artificial slow timelines and no stop gates: queued work is
started and finished without waiting for a schedule, a batch, or
an external approval.

## Open-source community

proofbox is an open-source project. Community pull requests are
welcomed, reviewed, and merged through the normal review process
in CONTRIBUTING.md. Contributors sign off their commits and
offer contributions under the project's license.
