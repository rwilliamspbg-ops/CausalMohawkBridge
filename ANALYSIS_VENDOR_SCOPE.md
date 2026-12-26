# Minimal real-analysis fragment — scope (Theorem 5.2 analytic clause)

Status: **scoping** (this document). The fragment is *vendored* into the repo
(no Mathlib), so the project becomes "core Lean 4.14 + a minimal vendored
analysis fragment" rather than strictly core-only. This file is the plan; the
implementation backlog is at the bottom.

## 1. Goal

Formalize the analytic **“uniform approximation on compact sets”** clause of
Theorem 5.2, on top of a minimal real-analysis fragment vendored into
`CausalMohawkBridge/` (still no Mathlib, no external dependencies). Acceptance:
the clause is a proved theorem (no `sorry`, no global axiom), the fragment
builds, `make ci` is green, and the root `#print axioms` audit stays within
`[propext, Quot.sound]` / `Classical.choice`.

## 2. Source statement — pin before implementing

`PREPRINT_MAPPING.md` records the clause as **inferred** from the private
correspondence (“common refining domains for bounded finite compositions of
affine Lorentz transformations”; analytic element “uniform approximation on
compact sets”). The preprint itself is **not** in the repo, and the wording is
not quoted. **Step 0 is to pin the exact statement** (confirm against the
pretext/author) before writing code.

The finite-lattice work already proved is the discrete anchor:
`scaledWordApply_Q` (exact Q-scaling by `(denProd w)^2`),
`scaledWordApply_uniform_finite` (zero-error action on any finite point set),
`scaledWordApply_H`, `commonRefinement_scaledWord_apply`. The analytic clause
is the limiting/continuous generalization of that exact action on compacta.

Candidate readings (choose one with the author; each needs a precise
hypotheses/conclusion before formalization):

- **(R1) Approximation by refined integer maps.** For every compact `K` and
  `ε > 0` there is a common refining modulus `M` (from the gcd criterion) such
  that the refined/integer approximation to `w` agrees with `w` on `K` within
  `ε`, uniformly in `K`.
- **(R2) Uniform continuity / equicontinuity.** The affine word (and its
  refinements) is uniformly continuous on compacta, and the family is
  equicontinuous, giving a uniform approximation/convergence statement.
- **(R3) Uniform convergence of refinements.** As the refining modulus grows
  (or along the gcd chain), the refined maps converge uniformly to `w` on each
  compact set.

The exact quantifier order (“for every compact K and ε>0 there exists M…” vs
“for every ε>0 there is M such that for every compact K…”) and the approximation
target (the rational word vs its integer refinement) must be fixed.

## 3. Minimal fragment that must be vendored

Core Lean 4.14 has **no** `Real`, `Rat`, filters, or topology (verified:
`Real`, `Continuous`, `IsCompact`, `MetricSpace`, `Tendsto`, `Filter`,
`Set.Finite` are all absent). The fragment must therefore include, at minimum:

1. **`ℚ`** (core has no `Rat`): construction and basics — normalized pairs
   `(n, d)` with `d > 0`, `gcd n d = 1`, equality, order, field operations,
   and the needed lemmas (or a direct construction that avoids ℚ; ℚ is the
   cleaner path since ℝ is built from rationals).
2. **`ℝ`**: one construction — Cauchy sequences of `ℚ` modulo eventual equality,
   or Dedekind cuts of `ℚ` — with order (from `ℚ`), field operations, and
   **completeness** (least-upper-bound for bounded-above sets, or Cauchy
   completeness plus the specific results used). Completeness is the long pole.
3. **Metric/topology**: a metric (or uniform) structure on `ℝ²` (and the
   relevant space), `Continuous` (ε-δ or preimage-of-open), `IsCompact`
   (open-cover or sequential), uniform continuity, and the specific
   compactness/uniform-continuity facts the clause needs.
4. **The clause**: affine Lorentz maps are (uniformly) continuous; the finite
   word is; and the approximation/compactness argument (e.g. equicontinuity +
   compactness, or the specific refinement-convergence argument) instantiated
   on `ScaledLorentz`/the refined lattice.

## 4. Module layout

```
CausalMohawkBridge/Analysis/
  README.md            (this plan, short form; status: scoping)
  Q.lean               (ℚ construction + basics)
  Real.lean            (ℝ construction + order/field)
  Completeness.lean    (LUB / Cauchy completeness + key lemmas)
  Topology.lean        (metric, Continuous, IsCompact, uniform continuity)
  Theorem52.lean    (the clause; instantiates on ScaledLorentz / refined lattice)
```
Wired into `lakefile.lean` and imported by `CausalMohawkBridge.lean` (or a
dedicated import), with `Lorentz.lean` importing `Analysis.Theorem52` for the
clause. No Mathlib; still dependency-free.

## 5. Integration, constraints, docs

- Axiom audit must remain within `[propext, Quot.sound]` / `Classical.choice`;
  no `sorry`, no global axiom. (If completeness/LUB needs `Classical.choice`,
  that is within the allowed set.)
- Update `README.md`, `NONCLAIMS.md`, and `PREPRINT_MAPPING.md` after
  implementation: the clause moves from “open / needs normed infrastructure” to
  “proved on the vendored fragment,” and the repo identity becomes “core +
  vendored minimal analysis.”
- Build/CI: new modules compile; `make ci` green (build, audit, lint, vectors).
  The correspondence vectors are unaffected unless the clause yields checkable
  instances (then add pins).

## 6. Risks / hard parts

- **Completeness** (LUB or Cauchy completeness) is the bulk of the work;
  quotient/extensionality for Cauchy sequences and the order/field compatibility
  lemmas are non-trivial.
- **Statement pinning** (§2) is a blocker: formalizing the wrong reading wastes
  the completeness work.
- Performance/decidability of `#eval`/`norm_num` on the fragment; keep the
  fragment proof-oriented (no heavy computation).
- If the clause needs classical choice in completeness, that is allowed, but it
  must be reflected in the root `#print axioms` audit.

## 7. Phased backlog

0. **Pin the statement** (confirm R1/R2/R3 and the quantifier order with the
   author/preprint). *Blocker.*
1. `Q.lean`: ℚ construction + basics (equality, order, field, lemmas).
2. `Real.lean`: ℝ construction + order/field compatibility.
3. `Completeness.lean`: LUB / Cauchy completeness + the specific lemmas.
4. `Topology.lean`: metric, `Continuous`, `IsCompact`, uniform continuity.
5. `Theorem52.lean`: affine/word uniform continuity + the approximation or
   convergence theorem; instantiate on `ScaledLorentz`/refined lattice;
   integrate with `Lorentz.lean`.
6. Docs update, `make ci`, axiom audit, commit + PR.

## 8. Acceptance criteria

- The clause is stated exactly as confirmed and **proved** (no `sorry`, no
  global axiom).
- Fragment builds with no Mathlib; `lake build` and `make ci` green.
- Root `#print axioms` for the new theorems stays within the allowed set.
- README/NONCLAIMS/PREPRINT_MAPPING updated to match.
- A short note in `Analysis/README.md` recording what was vendored and the
  clause’s final statement.

Effort: qualitative — completeness is the long pole (several hundred to low
thousands of lines); phases 1–4 are foundational, phase 5 is the actual clause.
Start with step 0 (statement pinning), since everything else depends on it.