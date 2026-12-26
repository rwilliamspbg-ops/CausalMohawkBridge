# Minimal real-analysis fragment (vendored, no Mathlib)

Purpose: formalize the analytic “uniform approximation on compact sets” clause
of Theorem 5.2 on top of a minimal real-analysis fragment vendored into this
repository. Core Lean 4.14 has no `Real`, `Rat`, filters, or topology, so the
fragment must provide `ℚ`, `ℝ` (with completeness), and the metric/topology
facts the clause needs.

Status: **scoping**. See `ANALYSIS_VENDOR_SCOPE.md` at the repo root for the
full plan: source-statement pinning (step 0), the fragment contents (ℚ, ℝ,
completeness, topology), module layout (`Q.lean`, `Real.lean`,
`Completeness.lean`, `Topology.lean`, `Theorem52.lean`), risks (completeness is
the long pole; the exact clause must be pinned first), phased backlog, and
acceptance criteria (proved, no `sorry`/global axiom, `make ci` green, clean
`#print axioms`, docs updated).

Planned modules (not yet created):
- `Q.lean` — ℚ construction + basics.
- `Real.lean` — ℝ construction + order/field.
- `Completeness.lean` — LUB / Cauchy completeness + key lemmas.
- `Topology.lean` — metric, `Continuous`, `IsCompact`, uniform continuity.
- `Theorem52.lean` — the clause, instantiated on `ScaledLorentz`/the refined
  lattice; integrated with `Lorentz.lean`.

Constraints: no Mathlib, no external dependencies; no `sorry`/global axiom;
root `#print axioms` stays within `[propext, Quot.sound]` / `Classical.choice`.