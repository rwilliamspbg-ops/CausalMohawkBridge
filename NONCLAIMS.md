# Non-claims

What this repository does **not** establish. Stated explicitly so the proved
results in `README.md` are not over-read.

## Open mathematics

1. **Theorem 5.2, analytic clause.** The preprint's literal "uniform
   approximation on compact sets" statement (uniform ε-approximation on compact
   subsets of ℝ) is not formalized: it needs a normed-space and compactness
   infrastructure that this Mathlib-free toolchain does not carry. What is
   proved: the domain clause (`Lorentz.commonRefinement_*`), exact preservation
   on the refined lattice (`Lorentz.Q_scaled`, `Q_word`), the word-level exact
   action for scaled-Lorentz words (`Lorentz.scaledWordApply_Q`, scaling Q by
   the explicit `(denProd w)^2` factor), sublattice preservation
   (`Lorentz.scaledWordApply_H`, `commonRefinement_scaledWord_apply`), and the
   finite-lattice uniform-approximation clause — the refined word acts exactly
   (zero error) on any finite set of points
   (`Lorentz.scaledWordApply_uniform_finite`). The only remaining gap is the
   topological ε-uniform version on arbitrary compact subsets of ℝ.
2. **"Arbitrarily fine" affine refinement.** For a word with nonzero
   translation part, a common refining modulus must *divide* every translation
   component (`Lorentz.hMap_iff_dvd_cd`), so the modulus is bounded above. The
   precise form is the **GCD criterion** `Lorentz.commonRefinement_iff_gcd`:
   `M > 0` is a common refining domain iff `M.natAbs` divides the gcd of all
   translation components (`Lorentz.translationGcd`), and the unbounded version
   is `Lorentz.arbitrarilyFine_iff_gcd` (every positive modulus works iff that
   gcd is `0`, i.e. the word is linear by `arbitrarilyFine_iff`).
3. **`n ≥ 4`.** The Lean no-winding statements assume `2 ≤ n` (plus
   `n % 2 = 0` where parity is used), not the preprint's `n ≥ 4`. This
   weakening is harmless: under `4·B < sp` the window is a single point
   (`ParityQuotient.window_eq_zero`), so `n = 1` is vacuous rather than a
   counterexample, and `0 < sp` is redundant (it is forced by the other
   hypotheses). The remaining gap is the preprint's own convention, not the
   bound.

## Infrastructure limits

4. **No `Rat`.** Core Lean 4.14 has no rational type, so the rational
   inequality itself is not stated. What is proved is the integer bridge
   `Composition.cleared_iff_cross`: `f · 2^(m+k) ≤ 2^m · 3^m` is equivalent to
   `f · 2^k ≤ 3^m`, the integer shadow of `f / 2^m ≤ (3/4)^m · 2^(m-k)`
   (cross-multiply by the positive denominators, then cancel `2^m`).
   `Composition.probRepairProb` is the probability statement in cleared form;
   `Composition.probRepair` is a raw *count* bound and its `3^m` instance is
   exponentially large, not a probability.
5. **No `LinearOrder Float`.** `SelectionEquivalence.FloatOrderLaws` is an
   explicit structure argument (the eight IEEE-754 order laws for non-NaN
   doubles), not a derivation. See the scope note at that declaration and the
   per-field use-site map in `FLOAT_ORDER_LEDGER.md`.

## Empirical, not machine-checked

6. **Go ↔ Lean correspondence.** Lean cannot invoke Go, so the cross-language
   agreement is not *proved*. It is guarded in both directions: the Lean side
   is checked by `Correspondence.lean` (`#eval`, Multi-Krum) and by the drift
   gate (`scripts/check_correspondence_vectors.py --check`, which regenerates
   `correspondence_vectors.json` from `CorrespondencePins.pins` and diffs it).
   All 45 pins — 9 `multiKrum.*` (six uncapped, three capped with
   `k = n-2f`, `m` capped at `n-f`) and 36 Chernoff/Lorentz cases transcribed
   from upstream's `internal/chernoff_lean_correspondence_test.go` — agree with
   the vendored fixtures `upstream/correspondence_vectors.json` and
   `upstream/chernoff_lorentz_vectors.json` under strict, prefix-scoped gates.
   The only upstream keys not covered here are `composeRDP`/
   `gaussianStepRDP`, which are out of scope. The Go halves live in
   `Sovereign-Mohawk-Proto`; they pass, but that is a test, not a proof of
   agreement.

## Provenance

7. **The preprint text is not in this repository.** `PREPRINT_MAPPING.md`
   reconstructs the source statements from the private correspondence that
   motivated the work and marks each row quoted vs. inferred. Until the
   preprint is added, the mapping is a claim about intent, not a transcription.
8. **The lattice-spacing convention is assumed.** `ParityQuotient.Window`
   reads `sp` as the lattice spacing (`n·sp` is the circumference, `B` the
   window half-width in physical units). This is the reading that makes
   `4·B < n·sp` the discrete `ℓ_n > 4B`; the preprint's own convention should be
   checked against it.
