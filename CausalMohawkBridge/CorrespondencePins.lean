import CausalMohawkBridge.KrumVectors
import CausalMohawkBridge.Chernoff
import CausalMohawkBridge.Lorentz

/-!!!
# Correspondence pins beyond Multi-Krum (Chernoff + Lorentz)

The drift gate's single source of truth: `pins`, a list of `key → rendered
Lean-computed value`. It covers the nine Multi-Krum vectors (recomputed from
the spec, not the pinned table) plus the Chernoff and Lorentz cases transcribed
from upstream's `internal/chernoff_lean_correspondence_test.go`, whose hardcoded
`#eval` values are the upstream expectation.

The generator (`scripts/gen_correspondence_vectors.lean`) emits these as
`key<TAB>value`; `scripts/check_correspondence_vectors.py --check` diffs them
against the committed JSON, so a Lean-side change that moves any of these values
fails CI. Values are rendered with `toString` (Ints) or space-separated indices
(List Nat).
-/
namespace CausalMohawkBridge.CorrespondencePins

open KrumVectors
open KrumSpec
open CausalMohawkBridge.Chernoff
open CausalMohawkBridge.Lorentz

/-- Space-separated rendering of an index list. -/
def renderIdx (xs : List Nat) : String :=
  xs.foldl (fun a b => if a.isEmpty then toString b else a ++ " " ++ toString b) ""

/-- Two integers rendered as `LHS RHS`. -/
def pairStr (a b : Int) : String := toString a ++ " " ++ toString b

/-- Generic affine apply, for the arbitrary-`a,b` scaling cases (no `ALorentz`
    hypothesis, which requires `a²-b² = 1`). -/
def aapply (a b ct cj : Int) (p : Int × Int) : Int × Int :=
  (a * p.1 + b * p.2 + ct, b * p.1 + a * p.2 + cj)

/-- Multi-Krum pins, recomputed from the spec with the same effective
    `k`/`m` as the runtime table (`effNeighbors`/`effSelections`). -/
def multiKrumPins : List (String × String) :=
  (vectors.map fun v =>
    (v.key, renderIdx (multiKrumSelectManyImpl v.nodes (effSelections v) (effNeighbors v))))

/-- Chernoff pins: `choose`, `sumTo`, `tail`, the binomial LHS, the `z = 2`
    tail bound, and its cleared form. -/
def chernoffPins : List (String × String) :=
  [ ("chernoff.choose_n5_k3", toString (choose 5 3)),
    ("chernoff.choose_n5_k0", toString (choose 5 0)),
    ("chernoff.choose_n0_k0", toString (choose 0 0)),
    ("chernoff.choose_n0_k1", toString (choose 0 1)),
    ("chernoff.choose_n5_k6", toString (choose 5 6)),
    ("chernoff.choose_n10_k5", toString (choose 10 5)),
    ("chernoff.sumTo_identity_n3", toString (sumTo 3 (fun i => (i : Int)))),
    ("chernoff.sumTo_choose4_n4", toString (sumTo 4 (fun i => choose 4 i))),
    ("chernoff.sumTo_pow2_n5", toString (sumTo 5 (fun i => (2 : Int) ^ i))),
    ("chernoff.tail_k3_m5", toString (tail 3 5)),
    ("chernoff.tail_k0_m5", toString (tail 0 5)),
    ("chernoff.tail_k5_m5", toString (tail 5 5)),
    ("chernoff.tail_k6_m5", toString (tail 6 5)),
    ("chernoff.tail_k2_m4", toString (tail 2 4)),
    ("chernoff.tail_k1_m3", toString (tail 1 3)),
    ("chernoff.binomial_m5_z2",
      toString (sumTo 5 (fun i => choose 5 i * (2 : Int) ^ i))),
    ("chernoff.binomial_m5_zneg1",
      toString (sumTo 5 (fun i => choose 5 i * (-1 : Int) ^ i))),
    ("chernoff.binomial_m6_z3",
      toString (sumTo 6 (fun i => choose 6 i * (3 : Int) ^ i))),
    ("chernoff.binomial_m0_z2",
      toString (sumTo 0 (fun i => choose 0 i * (2 : Int) ^ i))),
    ("chernoff.binomial_m4_z1",
      toString (sumTo 4 (fun i => choose 4 i * (1 : Int) ^ i))),
    ("chernoff.tail_bound_z2_k3_m5",
      pairStr ((2 : Int) ^ 3 * tail 3 5) ((3 : Int) ^ 5)),
    ("chernoff.tail_bound_z2_k0_m5",
      pairStr ((2 : Int) ^ 0 * tail 0 5) ((3 : Int) ^ 5)),
    ("chernoff.tail_bound_z2_k5_m5",
      pairStr ((2 : Int) ^ 5 * tail 5 5) ((3 : Int) ^ 5)),
    ("chernoff.tail_bound_z2_k2_m4",
      pairStr ((2 : Int) ^ 2 * tail 2 4) ((3 : Int) ^ 4)),
    ("chernoff.tail_cleared_k3_m5",
      pairStr (tail 3 5 * (2 : Int) ^ (5 + 3)) ((2 : Int) ^ 5 * (3 : Int) ^ 5)),
    ("chernoff.tail_cleared_k2_m4",
      pairStr (tail 2 4 * (2 : Int) ^ (4 + 2)) ((2 : Int) ^ 4 * (3 : Int) ^ 4)) ]

/-- Lorentz pins: the interval identity's LHS, `Q_apply_sub` on the four
    integer `ALorentz` maps, and the arbitrary-`a,b` scaled-difference values. -/
def lorentzPins : List (String × String) :=
  [ ("lorentz.interval_aux_a3_b2_x5_y7",
      toString (((3 : Int) * 5 + 2 * 7)^2 - (2 * 5 + 3 * 7)^2)),
    ("lorentz.interval_aux_a_neg4_b1_x2_y_neg3",
      toString (((-4 : Int) * 2 + 1 * -3)^2 - (1 * 2 + -4 * -3)^2)),
    ("lorentz.interval_aux_a5_b_neg5_x2_y2",
      toString (((5 : Int) * 2 + -5 * 2)^2 - (-5 * 2 + 5 * 2)^2)),
    ("lorentz.interval_aux_a2_b3_x7_y_neg5",
      toString (((2 : Int) * 7 + 3 * -5)^2 - (3 * 7 + 2 * -5)^2)),
    ("lorentz.Q_apply_sub_a1_b0_ct4_cj_neg3",
      toString (Q (psub ((⟨1, 0, 4, -3, by decide⟩ : ALorentz).apply (1, 2))
                         ((⟨1, 0, 4, -3, by decide⟩ : ALorentz).apply (4, -1))))),
    ("lorentz.Q_apply_sub_a_neg1_b0_ct7_cj11",
      toString (Q (psub ((⟨-1, 0, 7, 11, by decide⟩ : ALorentz).apply (5, -2))
                         ((⟨-1, 0, 7, 11, by decide⟩ : ALorentz).apply (-3, 6))))),
    ("lorentz.Q_apply_sub_identity_translation_free",
      toString (Q (psub ((⟨1, 0, 0, 0, by decide⟩ : ALorentz).apply (3, 1))
                         ((⟨1, 0, 0, 0, by decide⟩ : ALorentz).apply (1, 2))))),
    ("lorentz.Q_apply_sub_a_neg1_b0_ct_neg5_cj2",
      toString (Q (psub ((⟨-1, 0, -5, 2, by decide⟩ : ALorentz).apply (10, 4))
                         ((⟨-1, 0, -5, 2, by decide⟩ : ALorentz).apply (3, 9))))),
    ("lorentz.affine_difference_a3_b2",
      toString (Q (psub (aapply 3 2 4 (-3) (4, 1)) (aapply 3 2 4 (-3) (1, 2))))),
    ("lorentz.affine_difference_a2_b1",
      toString (Q (psub (aapply 2 1 0 0 (5, -2)) (aapply 2 1 0 0 (1, 1))))) ]

/-- All pins: Multi-Krum recomputed, then Chernoff, then Lorentz. -/
def pins : List (String × String) :=
  multiKrumPins ++ chernoffPins ++ lorentzPins

end CausalMohawkBridge.CorrespondencePins