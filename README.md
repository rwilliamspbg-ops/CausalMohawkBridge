# CausalMohawkBridge

A Mathlib-free Lean 4.14.0 formalization bridging two sources:

- the **causal-lattice / parity-quotient preprint** — Theorem 3.1 causal geometry
  (null coordinates, parity sector, spatial quotient) and the Theorem 5.2
  common-domain result for affine Lorentz words; and
- the **Sovereign-Mohawk-Proto epoch model** — Multi-Krum selection, epoch
  rotation, and the Byzantine safety envelope `n > 2f + 2`.

What is actually proved: every lattice generator step is exactly one epoch
rotation, so a causal path of length `Δt` induces a rotation chain of length
exactly `Δt` — a counting statement about this encoding, not a structural
equivalence between the causal lattice and the epoch model — and the pair
(parity sector, Krum envelope) is preserved by a causal step followed by a
rotation (`Bridge.bridge_parity`, `PreprintBridge.PEvent_step`). `EpochRot.reach_to_rot`
states the counting result with an explicit length.

## Toolchain

- `leanprover/lean4:v4.14.0` (see `lean-toolchain`).
- **No Mathlib** and no external dependencies; `lakefile.lean` declares a single
  `lean_lib`. All modules are written against Lean core only.

## Module map

| Module | Contents |
| --- | --- |
| `CausalLattice.lean` | Lifted lattice events, generator steps `stepPlus`/`stepMinus`, reachability `Reach`, parity sector `OnParity`, null coordinates `u = t+j`, `v = t-j`. |
| `EpochTransition.lean` | Mohawk epoch state `(epoch, n, f)`, Krum envelope `2f+2 < n`, single step and `StepStar` transitions. |
| `Bridge.lean` | A causal path induces an epoch-rotation chain advancing by the causal `t`-gap, with parity and envelope preserved. |
| `KrumSpec.lean` | Faithful Mathlib-free port of the upstream Multi-Krum selection specification. |
| `KrumRefinement.lean` | Row-12 refinement lemmas; identifies `Mohawk.krumEnvelope` with upstream `bftImplSafe`. |
| `CausalOrder.lean` | Reachability characterized as null-coordinate order with an even `u`-gap. |
| `EpochRot.lean` | Explicit-length rotation relation `Rot`; causal distance equals rotation count. |
| `Correspondence.lean` | Re-evaluates the nine Go-pinned Multi-Krum vectors on the Lean side to catch port drift. |
| `CorrespondencePins.lean` | Drift-gate source of truth: 45 pins (9 Multi-Krum recomputed + 26 Chernoff + 10 Lorentz), rendered for the generator. |
| `SelectionEquivalence.lean` | General-`m` Multi-Krum selection equals `multiKrumSelectImpl` at `m = 1`; `FloatOrderLaws` trust boundary. |
| `NullCoordinates.lean` | `r = (t+j)/2`, `l = (t-j)/2`; Theorem 3.1(i): on the parity sector, reachability is coordinatewise order. |
| `ParityQuotient.lean` | Spatial quotient `j mod n`; even-`n` parity preservation and the no-winding lift condition. |
| `PreprintBridge.lean` | Theorem 3.1 composite: parity descent, no-winding lift (spacing `sp`), epoch count = null-increment sum. |
| `Lorentz.lean` | Integer affine Lorentz words on refining sublattices; Theorem 5.2 domain and exact-preservation clauses. |
| `Composition.lean` | Abstract local-to-global composition vocabulary, instantiated on the deterministic systems; Chernoff normalisation. |
| `Chernoff.lean` | Self-contained binomial identity and exponential tail bound in integer form. |
| `KrumVectors.lean` | The nine pinned correspondence vectors (six uncapped, three capped with `k = n-2f`, `m` capped at `n-f`) shared by the runtime checks and the drift-gate generator. |
| `Analysis/Q.lean` | Minimal rationals ℚ — quotient of `PosDen` integer pairs by cross-multiplication `rel`, representative arithmetic (`addRep`/`mulRep`/`negRep`), and Quot-level `add`/`mul`/`neg` with well-definedness (phase 1b foundation of the vendored analysis fragment). |

`CausalMohawkBridge.lean` (root) imports all of the above and carries the
`#print axioms` audit lines.

## Vendored real-analysis fragment (phase 1)

Core Lean 4.14 has no `Real`, `Rat`, filters, or topology, so the Theorem 5.2
analytic "uniform approximation on compact sets" clause needs a minimal
vendored fragment. `CausalMohawkBridge/Analysis/Q.lean` implements the ℚ
foundation — `PosDen`, cross-multiplication `rel`, representative arithmetic
(`addRep`/`mulRep`/`negRep`), and Quot-level `add`/`mul`/`neg` with
well-definedness — and builds. The plan (ℚ → ℝ → completeness → topology →
Theorem 5.2) is in [`ANALYSIS_VENDOR_SCOPE.md`](ANALYSIS_VENDOR_SCOPE.md) and
[`CausalMohawkBridge/Analysis/README.md`](CausalMohawkBridge/Analysis/README.md).
Phase 1b operations are in; `inv` (with sign handling), order /
`Field`/`LinearOrderedField`, ℝ, completeness, topology, and the Theorem 5.2
clause are next. Constraint: no Mathlib, no external dependencies, no
`sorry`/global axiom; the root `#print axioms` stays within
`[propext, Quot.sound]` / `Classical.choice`.

## Build and verify

```sh
lake build
```

Building the root elaborates every module and emits the `#print axioms` output
for the 51 audited theorems listed in `CausalMohawkBridge.lean`. To run the audit
on the root alone:

```sh
lake env lean CausalMohawkBridge.lean
```

`make ci` runs the same gate as `.github/workflows/build.yml`: `build`,
`audit`, `lint` (the vacuous-claim scan in `scripts/lint_vacuous_claims.py`,
which has no exemption mechanism), and the correspondence drift gate
(`scripts/check_correspondence_vectors.py --check`: regenerate
`correspondence_vectors.json` from `CorrespondencePins.pins` and diff, plus
strict, prefix-scoped syncs against the vendored upstream fixtures —
`upstream/correspondence_vectors.json` for the nine `multiKrum.*` keys and
`upstream/chernoff_lorentz_vectors.json` for the 36 Chernoff/Lorentz keys — so
a spec change that moves any value fails CI).

No `sorry` or global `axiom` appears in the sources. The 45 pins (9 Multi-Krum
recomputed + 26 Chernoff + 10 Lorentz) are regenerated from Lean and diffed;
the nine Multi-Krum also have runtime `#eval` checks in `Correspondence.lean`.
All 45 agree with the transcribed upstream expectations under the strict gates;
the only upstream keys not covered here are `composeRDP`/`gaussianStepRDP`,
which are out of scope.

## Provenance and non-claims

- `PREPRINT_MAPPING.md` maps the external preprint's statements to the Lean
  theorems and logs every deviation (strengthened / weakened / analogue / open).
  The preprint text is **not** in this repository; the mapping is reconstructed
  from the correspondence that motivated the work.
- `NONCLAIMS.md` lists what is deliberately not established: the Theorem 5.2
  analytic clause, "arbitrarily fine" affine refinement, the missing `Rat`,
  the `FloatOrderLaws` trust boundary, and the empirical (not machine-checked)
  Go↔Lean correspondence.

## Claim status

### Proved — headline theorems

- **Causal geometry (Theorem 3.1 reading).**
  `CausalLattice.reach_iff_null`, `CausalOrder.null_iff_uv_order`,
  `CausalOrder.reach_iff_uv_order` (reachability = null-coordinate order plus
  an even `u`-gap), `NullCoordinates.reach_iff_rl_order` (on the parity sector,
  reachability = coordinatewise order in `r`, `l`), `NullCoordinates.reach_antisymm`,
  `NullCoordinates.reach_t_eq_rl`.
- **Parity quotient.** `ParityQuotient.q_parity` (even `n` preserves the parity
  sector), `ParityQuotient.reach_of_qReach_of_noWinding` (discrete `ℓ_n > 4B`
  implies quotient reachability lifts), `ParityQuotient.reach_j_bound`,
  `reach_of_qReach_of_noWinding_unit` (`sp = 1`), and the negative controls
  `noWinding_hypothesis_load_bearing`, `q_parity_odd_counterexample`.
- **Epoch bridge.** `Bridge.reach_to_epochs`, `EpochRot.Rot.epoch_eq`,
  `EpochRot.reach_to_rot`, `PreprintBridge.epoch_count_eq_rl`,
  `PreprintBridge.epoch_count_quotient` (rotation count = sum of null-coordinate
  increments), `PreprintBridge.theorem31` (composite: parity preservation along
  the lift `OnParity e₁ → OnParity e₂` ∧ quotient-to-lift ∧ epoch count, for
  even `n` and spacing `sp`; the parity conjunct is an implication along the
  lift, not a quotient descent).
- **Multi-Krum.** `KrumRefinement.go_neighbors_valid`, `go_neighbors_no_clamp`,
  `multiKrumSelectSafe_none_outside_envelope`, `krumEnvelope_iff_bftImplSafe`,
  `bft_impl_refines_spec`, and
  `SelectionEquivalence.multiKrumSelectManyImpl_one_eq_multiKrumSelectImpl`
  (`m = 1` agreement, conditioned on `FloatOrderLaws`).
- **Theorem 5.2 core (Lorentz).** `Lorentz.commonRefinement_exists`,
  `commonRefinement_fine`, `commonRefinement_of_dvd_cd`,
  `commonRefinement_linear_arbitrary`, `hMap_iff_dvd_cd` (invariance iff the
  modulus divides the translation part), `sq_sub_eq_one` (over `Int`,
  `a²-b²=1` forces `(a,b)=(±1,0)`, so the integer affine group is degenerate and
  the non-trivial content is `ScaledLorentz`), `sq_sub_eq_one_converse`,
  `Q_scaled`, `Q_word`.
- **Chernoff.** `Chernoff.binomial`, `Chernoff.tail_bound`, `tailNat_bound`,
  `tailNat_le`, `tailNat_cleared`, `tail_bound_z_lt_one` (negative control);
  normalisation in `Composition.chernoff_tail_two`,
  `chernoff_probability_bound`, `chernoff_probability_tail`,
  `chernoff_probability_form`, `chernoff_probability_bound_nat`,
  `Composition.probRepairProb` (probability form) and
  `Composition.tailProbSys_prob`.
- **Composition vocabulary.** `Composition.preservesStar_of_preserves`,
  `causalSys_preserves`, `epochSys_preserves`, `lorentzQSys_preserves`,
  `scaledLorentzQSys_preserves` (non-degenerate rational Lorentz instance,
  via `qPreservesScaled`), `nullQSys_preserves`, `probRepair_of_le`.

### Negative-control coverage

Only the hypotheses in this table have a machine-checked refutation when
dropped. The rest are redundant or not independently falsifiable — a weaker
claim than "load-bearing", and stated as such.

| Hypothesis | Status | Counterexample / note |
| --- | --- | --- |
| `4·B < n·sp` in no-winding | load-bearing | `ParityQuotient.noWinding_hypothesis_load_bearing` |
| `Window B sp e₂` in no-winding | load-bearing | `ParityQuotient.window_hypothesis_load_bearing` (`n=100, sp=1, B=3`; `e₂=(0,100)` outside the window) |
| `n % 2 = 0` in `q_parity` | load-bearing | `ParityQuotient.q_parity_odd_counterexample` |
| `1 ≤ z` in `tail_bound` | load-bearing | `Chernoff.tail_bound_z_lt_one` |
| `b = 0` in `sq_sub_eq_one` | load-bearing | `Lorentz.sq_sub_eq_one_converse` |
| `0 < sp` in no-winding | **redundant** | `sp = 0` forces `B = 0`, which violates `4·B < n·sp`; the hypothesis set is then empty, so no counterexample exists |
| `2 ≤ n` in no-winding | **redundant** | under `4·B < sp` the window is a single point (`ParityQuotient.window_eq_zero`), so `n = 1` is vacuous rather than a counterexample; the `n = 1` lift holds trivially |
| `FloatOrderLaws` | assumption | no negative control: refuting an assumption is not testing it. It is an explicit argument, not an axiom |

### Deliberately not formalized

- The literal topological **"uniform ε-approximation on compact subsets of
  ℝ"** clause of Theorem 5.2, which needs a normed/compactness infrastructure
  this project does not carry. What *is* formalized: the domain clause
  (`commonRefinement_*`), the exact-preservation clause (`Q_scaled`, `Q_word`),
  the word-level exact action for scaled-Lorentz words
  (`Lorentz.scaledWordApply_Q`, scaling Q by `(denProd w)^2`), sublattice
  preservation (`Lorentz.scaledWordApply_H`,
  `commonRefinement_scaledWord_apply`), and the finite-lattice
  uniform-approximation clause (`Lorentz.scaledWordApply_uniform_finite`: the
  refined word acts exactly — zero error — on any finite set of points).
- **Probability bounds are stated in cleared-integer form.** Core 4.14 has no
  `Rat`, so the tail comparison is e.g.
  `f * 2^(m+k) ≤ 2^m * 3^m` (equivalently `f / 2^m ≤ (3/4)^m · 2^(m-k)`) rather
  than a rational inequality.
- **Go ↔ Lean correspondence scope.** The drift gate covers 45 pins: the nine
  Multi-Krum vectors and 36 Chernoff/Lorentz cases transcribed from upstream's
  `internal/chernoff_lean_correspondence_test.go`. The Go halves live upstream
  in `internal/multikrum_lean_correspondence_test.go` and
  `internal/chernoff_lean_correspondence_test.go`; this repository re-evaluates
  the Lean side only, and the upstream expectations are vendored under
  `upstream/` (transcribed from the Go test's hardcoded values).
- `SelectionEquivalence.FloatOrderLaws` (IEEE-754 comparison laws for non-NaN
  doubles) is an **explicit structure argument, not an axiom** — the single
  trust boundary of that module, visible at each use site.

See `NONCLAIMS.md` for the full list, including the `probRepair` count-vs-probability
distinction, the missing `n ≥ 4`, and the assumed lattice-spacing convention.
Every load-bearing hypothesis has a machine-checked negative control (see
`PREPRINT_MAPPING.md`).
