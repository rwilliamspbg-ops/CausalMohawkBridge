# FloatOrderLaws use-site ledger

Single trust boundary of the Multi-Krum refinement
(`CausalMohawkBridge/SelectionEquivalence.lean`). `FloatOrderLaws` is an
**explicit structure argument** to every theorem that needs it — never a global
`axiom` — so each assumption is visible at its use site. This ledger maps every
field to the lines that actually use it, and every theorem to the fields it
requires (directly or through helpers).

## The eight laws

All quantifiers are over `Float`; every field carries the non-NaN side conditions
shown. `NaN` is excluded because `Float`'s opaque comparison is not a total order
on it (`0.0/0.0 ≤ 0.0/0.0` is `false`).

| field | statement (abridged) | NaN hypotheses |
| --- | --- | --- |
| `le_refl` | `a ≤ a` | `¬ a.isNaN` |
| `le_of_lt` | `a < b → a ≤ b` | `¬ a.isNaN`, `¬ b.isNaN` |
| `not_lt_iff_le` | `(¬ a < b) ↔ b ≤ a` | `¬ a.isNaN`, `¬ b.isNaN` |
| `not_le_iff_lt` | `(¬ a ≤ b) ↔ b < a` | `¬ a.isNaN`, `¬ b.isNaN` |
| `le_antisymm` | `a ≤ b → b ≤ a → a = b` | `¬ a.isNaN`, `¬ b.isNaN` |
| `lt_of_lt_of_le` | `a < b → b ≤ c → a < c` | `¬ a.isNaN`, `¬ b.isNaN`, `¬ c.isNaN` |
| `le_of_le_of_le` | `a ≤ b → b ≤ c → a ≤ c` | `¬ a.isNaN`, `¬ b.isNaN`, `¬ c.isNaN` |
| `lt_irrefl` | `¬ a < a` | `¬ a.isNaN` |

## Direct use sites (field → line → theorem)

| field | lines | theorem(s) |
| --- | --- | --- |
| `le_refl` | 168, 218, 293, 313 | `argminAux_spec`, `argmin?_isMinIdx`, `minFoldPair_spec` |
| `le_of_lt` | 164, 327 | `argminAux_spec`, `minFoldPair_spec` |
| `not_lt_iff_le` | 179 | `argminAux_spec` |
| `not_le_iff_lt` | 323 | `minFoldPair_spec` |
| `le_antisymm` | 105 | `IsMinIdx_unique` |
| `lt_of_lt_of_le` | 164, 173 | `argminAux_spec` |
| `le_of_le_of_le` | 316 | `minFoldPair_spec` |
| `lt_irrefl` | 175, 334 | `argminAux_spec`, `minFoldPair_spec` |

All eight fields are exercised directly; no field is dead.

## Theorems taking `L` and what they require

| theorem | line | direct fields | transitively requires |
| --- | --- | --- | --- |
| `IsMinIdx_unique` | 97 | `le_antisymm` | `le_antisymm` |
| `argminAux_spec` | 119 | `le_refl`, `le_of_lt`, `lt_of_lt_of_le`, `lt_irrefl`, `not_lt_iff_le` | those five |
| `argmin?_isMinIdx` | 203 | `le_refl` | all of `argminAux_spec`'s five (via the call at 221) |
| `minFoldPair_spec` | 276 | `le_refl`, `le_of_lt`, `le_of_le_of_le`, `not_le_iff_lt`, `lt_irrefl` | those five |
| `multiKrumSelectManyImpl_one_selects_argmin_aux` | 428 | — (passes `L` to `minFoldPair_spec`, `argmin?_isMinIdx`, `IsMinIdx_unique`) | all eight |
| `multiKrumSelectManyImpl_one_selects_argmin` | 502 | — (calls the `_aux` theorem at 509) | all eight |
| `multiKrumSelectManyImpl_one_eq_multiKrumSelectImpl` | 521 | — (calls the wrapper at 528) | all eight |

So the two headline row-12 theorems (`..._one_selects_argmin` and
`..._one_eq_multiKrumSelectImpl`) depend on the full structure, but only through
the three helper theorems above; the helpers are where the individual fields are
consumed.

## Non-NaN side conditions

Every field's `¬ _.isNaN` argument is discharged from `NoNaNList` /
`NoNaNPairs` at the use site. The values being ordered are `neighborScore`
outputs — sums of non-negative squared distances of finite gradients — hence
finite and non-NaN; the file's scope note (lines 41–56) records the specific
failures if NaN were allowed (`le_refl` false, `le_antisymm` hypotheses
unsatisfiable, `lt_irrefl` true even for NaN).

## Independence from the runtime checks

`Correspondence.lean`'s `#eval` checks and the drift gate evaluate
`multiKrumSelectImpl` / `multiKrumSelectManyImpl` directly (the spec
definitions). They do **not** take `FloatOrderLaws`; the correspondence vectors
are therefore independent of this trust boundary. The structure affects only the
meta-theorems that relate general-`m` selection to the `m = 1` argmin.

## Why it is assumed rather than derived

Core Lean 4.14 has no `LinearOrder Float` and no `DecidableEq Float`, and
`Float` comparison goes through an opaque `floatSpec`. NaN breaks totality, so
the laws are stated per-call with explicit non-NaN hypotheses instead of as a
global total order. This is the single trust boundary of the refinement; the
rest of the module is proved from it by ordinary reasoning.