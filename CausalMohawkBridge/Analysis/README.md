# Minimal real-analysis fragment (vendored, no Mathlib)

Purpose: formalize the analytic “uniform approximation on compact sets” clause
of Theorem 5.2 on top of a minimal real-analysis fragment vendored into this
repository. Core Lean 4.14 has no `Real`, `Rat`, filters, or topology, so the
fragment must provide `ℚ`, `ℝ` (with completeness), and the metric/topology
facts the clause needs.

Status: **phase 1b operations in progress** — the ℚ representation (`PosDen`, `rel`, `Q`, coercions, representative arithmetic) plus the Quot-level `add`/`mul`/`neg` with their well-definedness proofs are in `Q.lean` and build. Remaining: Quot-level `inv` (with sign handling), the order (`le`) and `Field`/`LinearOrderedField` instances, then ℝ, completeness, topology, and the Theorerem 5.2 clause. See `ANALYSIS_VENDOR_SCOPE.md` at the repo root for the (`PosDen`, cross-multiplication `rel`, quotient `Q`, coercions `ofInt`/`ofNat`, and representative arithmetic `addRep`/`mulRep`/`negRep`) is implemented in `Q.lean` and builds. The Quot-level operations (well-definedness), order, `Field`/`LinearOrderedField` instances, `inv`, ℝ, completeness, topology, and the Theorem 5.2 clause are the next increments. See `ANALYSIS_VENDOR_SCOPE.md` at the repo root for the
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