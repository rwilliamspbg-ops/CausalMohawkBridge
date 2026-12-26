/-! # Minimal rationals ℚ

A quotient of integer pairs `(n, d)` with `d > 0`, identified by
cross-multiplication `n₁ * d₂ = n₂ * d₁`. This is the foundation of the
vendored real-analysis fragment (phase 1); ℝ, completeness, topology, and the
Theorem 5.2 clause build on it.
-/
namespace CausalMohawkBridge.Analysis

/-- A pair `(n, d)` with `d > 0`, representing `n / d`. -/
structure PosDen where
  num : Int
  den : Nat
  hden : 0 < den

/-- Cross-multiplication equality: `x` and `y` represent the same rational. -/
def rel (x y : PosDen) : Prop := x.num * y.den = y.num * x.den

theorem rel_refl (x : PosDen) : rel x x := by simp [rel]
theorem rel_symm {x y : PosDen} (h : rel x y) : rel y x := h.symm

/-- Representative addition. -/
def addRep (x y : PosDen) : PosDen :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

/-- Representative multiplication. -/
def mulRep (x y : PosDen) : PosDen :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

/-- Representative negation. -/
def negRep (x : PosDen) : PosDen :=
  ⟨-x.num, x.den, x.hden⟩

/-- `addRep` respects `rel` in its first argument. -/
theorem addRep_rel_left (xp xp' yp : PosDen) (h : rel xp xp') :
    rel (addRep xp yp) (addRep xp' yp) := by
  simp [rel, addRep] at h ⊢
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
  have hXY : xp.num * (↑xp'.den * (↑yp.den * ↑yp.den))
      = xp'.num * (↑xp.den * (↑yp.den * ↑yp.den)) := by
    calc
      xp.num * (↑xp'.den * (↑yp.den * ↑yp.den))
          = (xp.num * ↑xp'.den) * (↑yp.den * ↑yp.den) := by rw [← Int.mul_assoc]
      _ = (xp'.num * ↑xp.den) * (↑yp.den * ↑yp.den) := by rw [h]
      _ = xp'.num * (↑xp.den * (↑yp.den * ↑yp.den)) := by rw [Int.mul_assoc]
  rw [hXY]

/-- `addRep` respects `rel` in its second argument. -/
theorem addRep_rel_right (xp yp yp' : PosDen) (h : rel yp yp') :
    rel (addRep xp yp) (addRep xp yp') := by
  rw [show addRep xp yp = addRep yp xp by simp [addRep, Int.add_comm, Int.mul_comm, Nat.mul_comm],
      show addRep xp yp' = addRep yp' xp by simp [addRep, Int.add_comm, Int.mul_comm, Nat.mul_comm]]
  exact addRep_rel_left yp yp' xp h

/-- `mulRep` respects `rel` in its second argument (first fixed). -/
theorem mulRep_rel_right (xp yp yp' : PosDen) (h : rel yp yp') :
    rel (mulRep xp yp) (mulRep xp yp') := by
  simp [rel, mulRep] at h ⊢
  rw [show xp.num * yp.num * (↑xp.den * ↑yp'.den)
        = (xp.num * ↑xp.den) * (yp.num * ↑yp'.den) by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm],
      show xp.num * yp'.num * (↑xp.den * ↑yp.den)
        = (xp.num * ↑xp.den) * (yp'.num * ↑yp.den) by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]]
  rw [h]

/-- `mulRep` respects `rel` in its first argument (second fixed). -/
theorem mulRep_rel_left (xp xp' yp : PosDen) (h : rel xp xp') :
    rel (mulRep xp yp) (mulRep xp' yp) := by
  have h1 : mulRep xp yp = mulRep yp xp := by simp [mulRep, Int.mul_comm, Nat.mul_comm]
  have h2 : mulRep xp' yp = mulRep yp xp' := by simp [mulRep, Int.mul_comm, Nat.mul_comm]
  rw [h1, h2]
  exact mulRep_rel_right yp xp xp' h

/-- `negRep` respects `rel`. -/
theorem negRep_rel {xp xp' : PosDen} (h : rel xp xp') : rel (negRep xp) (negRep xp') := by
  simp [negRep, rel] at h ⊢
  rw [h]

/-- Representative inverse: `inv (n/d) = d/n` with sign kept on the numerator. -/
def invRep (x : PosDen) : PosDen :=
  if h : x.num = 0 then ⟨0, 1, by decide⟩
  else ⟨if x.num > 0 then x.den else -x.den, x.num.natAbs, by
    have hnz : x.num.natAbs ≠ 0 := by
      intro Hz
      exact h ((Int.natAbs_eq_zero).mp Hz)
    exact Nat.pos_of_ne_zero hnz⟩

/-- `invRep` respects `rel`. -/
theorem natAbs_neg_of_neg {a : Int} (h : a < 0) : a.natAbs = -a := by
  have h0 : 0 ≤ -a := by omega
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg h0]

theorem invRep_rel {xp xp' : PosDen} (h : rel xp xp') : rel (invRep xp) (invRep xp') := by
  simp [rel] at h
  have hzero : xp.num = 0 ↔ xp'.num = 0 := by
    constructor
    · intro hzp
      have h'' : (xp'.num : Int) * (xp.den : Int) = 0 := by simpa [hzp] using h.symm
      exact (Int.mul_eq_zero.mp h'').resolve_right (by exact_mod_cast (Nat.ne_of_gt xp.hden))
    · intro hzp'
      have h'' : (xp.num : Int) * (xp'.den : Int) = 0 := by simpa [hzp'] using h
      exact (Int.mul_eq_zero.mp h'').resolve_right (by exact_mod_cast (Nat.ne_of_gt xp'.hden))
  by_cases hzp : xp.num = 0
  · have hzp' : xp'.num = 0 := hzero.mp hzp
    simp [invRep, hzp, hzp', rel]
  · have hzp' : xp'.num ≠ 0 := by intro hz; exact hzp (hzero.mpr hz)
    have hpos_iff : 0 < (xp.num : Int) ↔ 0 < (xp'.num : Int) := by
      constructor
      · intro hp
        have hp' : 0 < (xp'.num : Int) * (xp.den : Int) := by rw [← h]; exact Int.mul_pos hp (by exact_mod_cast xp'.hden)
        have hle : (0 : Int) ≤ xp'.num := Int.le_of_mul_le_mul_right (by simpa using Int.le_of_lt hp') (by exact_mod_cast xp.hden)
        rcases Int.lt_or_gt_of_ne hzp' with hlt | hgt
        · exfalso; exact hzp' (Int.le_antisymm hle (Int.le_of_lt hlt)).symm
        · exact hgt
      · intro hp
        have hp' : 0 < (xp.num : Int) * (xp'.den : Int) := by rw [h]; exact Int.mul_pos hp (by exact_mod_cast xp.hden)
        have hle : (0 : Int) ≤ xp.num := Int.le_of_mul_le_mul_right (by simpa using Int.le_of_lt hp') (by exact_mod_cast xp'.hden)
        rcases Int.lt_or_gt_of_ne hzp with hlt | hgt
        · exfalso; exact hzp (Int.le_antisymm hle (Int.le_of_lt hlt)).symm
        · exact hgt
    rcases Int.lt_or_gt_of_ne hzp with hneg | hpos
    · have hneg' : xp'.num < 0 := by
        have hnot : ¬ 0 < (xp'.num : Int) := by
          intro hgt
          have : 0 < (xp.num : Int) := hpos_iff.mpr hgt
          exact hzp (Int.le_antisymm (Int.le_of_lt hneg) (Int.le_of_lt this))
        rcases Int.lt_or_gt_of_ne hzp' with hlt | hgt2
        · exact hlt
        · exact False.elim (hnot hgt2)
      have hnz1 : ¬ 0 < (xp.num : Int) := fun h0 => hzp (Int.le_antisymm (Int.le_of_lt hneg) (Int.le_of_lt h0))
      have hnz2 : ¬ 0 < (xp'.num : Int) := fun h0 => hzp' (Int.le_antisymm (Int.le_of_lt hneg') (Int.le_of_lt h0))
      simp [invRep, hzp, hzp', hneg, hneg', natAbs_neg_of_neg, rel, if_neg hnz1, if_neg hnz2]
      simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h.symm]
    · have hpos' : 0 < xp'.num := hpos_iff.mp hpos
      simp [invRep, hzp, hzp', hpos, hpos', Int.natAbs_of_nonneg (Int.le_of_lt hpos), Int.natAbs_of_nonneg (Int.le_of_lt hpos'), rel]
      simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h]

/-- The rationals, as a quotient of positive-denominator pairs. -/
def Q := Quot rel

namespace Q

/-- Embedding of an integer `n` as `n / 1`. -/
def ofInt (n : Int) : Q := Quot.mk rel ⟨n, 1, by decide⟩

/-- Embedding of a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : Q := ofInt (n : Int)

/-- Addition with the first representative fixed, lifting over the second. -/
def addAux (xp : PosDen) (y : Q) : Q :=
  Quot.lift (fun yp : PosDen => Quot.mk rel (addRep xp yp))
    (fun yp yp' h => Quot.sound (addRep_rel_right xp yp yp' h))
    y

/-- Addition on ℚ. -/
def add (x y : Q) : Q :=
  Quot.lift (fun xp : PosDen => addAux xp y)
    (fun xp xp' h => by
      show addAux xp y = addAux xp' y
      exact Quot.ind (β := fun q => addAux xp q = addAux xp' q)
        (fun yp => by simp [addAux]; exact Quot.sound (addRep_rel_left xp xp' yp h)) y)
    x

/-- Multiplication with the first representative fixed, lifting over the second. -/
def mulAux (xp : PosDen) (y : Q) : Q :=
  Quot.lift (fun yp : PosDen => Quot.mk rel (mulRep xp yp))
    (fun yp yp' h => Quot.sound (mulRep_rel_right xp yp yp' h))
    y

/-- Multiplication on ℚ. -/
def mul (x y : Q) : Q :=
  Quot.lift (fun xp : PosDen => mulAux xp y)
    (fun xp xp' h => by
      show mulAux xp y = mulAux xp' y
      exact Quot.ind (β := fun q => mulAux xp q = mulAux xp' q)
        (fun yp => by simp [mulAux]; exact Quot.sound (mulRep_rel_left xp xp' yp h)) y)
    x

/-- Negation on ℚ. -/
def neg (x : Q) : Q :=
  Quot.lift (fun xp : PosDen => Quot.mk rel (negRep xp))
    (fun _ _ h => Quot.sound (negRep_rel h))
    x

/-- Inversion on ℚ. -/
def inv (x : Q) : Q :=
  Quot.lift (fun xp : PosDen => Quot.mk rel (invRep xp))
    (fun _ _ h => Quot.sound (invRep_rel h))
    x

/-- Cross-multiplication order is preserved in the second argument. -/
theorem le_congr_right (xp yp yp' : PosDen) (h : rel yp yp') :
    ((xp.num : Int) * (yp.den : Int) ≤ (yp.num : Int) * (xp.den : Int))
      ↔ ((xp.num : Int) * (yp'.den : Int) ≤ (yp'.num : Int) * (xp.den : Int)) := by
  simp [rel] at h
  have hpos : (0 : Int) < (yp.den : Int) := by exact_mod_cast yp.hden
  have hpos' : (0 : Int) < (yp'.den : Int) := by exact_mod_cast yp'.hden
  -- h-step: swap yp.num*yp'.den -> yp'.num*yp.den on the right factor
  have hstep : (yp.num : Int) * (xp.den : Int) * (yp'.den : Int)
      = (yp'.num : Int) * (xp.den : Int) * (yp.den : Int) := by
    calc (yp.num : Int) * (xp.den : Int) * (yp'.den : Int)
        = yp.num * (xp.den * yp'.den) := by rw [Int.mul_assoc]
      _ = yp.num * (yp'.den * xp.den) := by rw [Int.mul_comm (xp.den : Int) (yp'.den : Int)]
      _ = (yp.num * yp'.den) * xp.den := by rw [Int.mul_assoc]
      _ = (yp'.num * yp.den) * xp.den := by rw [h]
      _ = yp'.num * (yp.den * xp.den) := by rw [Int.mul_assoc]
      _ = yp'.num * (xp.den * yp.den) := by rw [Int.mul_comm (yp.den : Int) (xp.den : Int)]
      _ = (yp'.num * xp.den) * yp.den := by rw [Int.mul_assoc]
  have hstep' : (yp'.num : Int) * (xp.den : Int) * (yp.den : Int)
      = (yp.num : Int) * (xp.den : Int) * (yp'.den : Int) := hstep.symm
  constructor
  · intro hle
    have h1 : (xp.num : Int) * (yp.den : Int) * (yp'.den : Int)
        ≤ (yp.num : Int) * (xp.den : Int) * (yp'.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.ofNat_nonneg yp'.den)
    have h2 : (xp.num : Int) * (yp'.den : Int) * (yp.den : Int)
        ≤ (yp'.num : Int) * (xp.den : Int) * (yp.den : Int) := by
      calc (xp.num : Int) * (yp'.den : Int) * (yp.den : Int)
          = (xp.num : Int) * (yp.den : Int) * (yp'.den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ ≤ (yp.num : Int) * (xp.den : Int) * (yp'.den : Int) := h1
        _ = (yp'.num : Int) * (xp.den : Int) * (yp.den : Int) := hstep
    exact Int.le_of_mul_le_mul_right h2 hpos
  · intro hle
    have h1 : (xp.num : Int) * (yp'.den : Int) * (yp.den : Int)
        ≤ (yp'.num : Int) * (xp.den : Int) * (yp.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.ofNat_nonneg yp.den)
    have h2 : (xp.num : Int) * (yp.den : Int) * (yp'.den : Int)
        ≤ (yp.num : Int) * (xp.den : Int) * (yp'.den : Int) := by
      calc (xp.num : Int) * (yp.den : Int) * (yp'.den : Int)
          = (xp.num : Int) * (yp'.den : Int) * (yp.den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ ≤ (yp'.num : Int) * (xp.den : Int) * (yp.den : Int) := h1
        _ = (yp.num : Int) * (xp.den : Int) * (yp'.den : Int) := hstep'
    exact Int.le_of_mul_le_mul_right h2 hpos'

/-- Cross-multiplication order is preserved in the first argument. -/
theorem le_congr_left (xp xp' yp : PosDen) (h : rel xp xp') :
    ((xp.num : Int) * (yp.den : Int) ≤ (yp.num : Int) * (xp.den : Int))
      ↔ ((xp'.num : Int) * (yp.den : Int) ≤ (yp.num : Int) * (xp'.den : Int)) := by
  simp [rel] at h
  have hpos : (0 : Int) < (xp.den : Int) := by exact_mod_cast xp.hden
  have hpos' : (0 : Int) < (xp'.den : Int) := by exact_mod_cast xp'.hden
  have hstep : (xp'.num : Int) * (yp.den : Int) * (xp.den : Int)
      = (xp.num : Int) * (yp.den : Int) * (xp'.den : Int) := by
    calc (xp'.num : Int) * (yp.den : Int) * (xp.den : Int)
        = (xp'.num : Int) * (xp.den : Int) * (yp.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (xp.num : Int) * (xp'.den : Int) * (yp.den : Int) := by rw [← h]
      _ = (xp.num : Int) * (yp.den : Int) * (xp'.den : Int) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hstep' : (xp.num : Int) * (yp.den : Int) * (xp'.den : Int)
      = (xp'.num : Int) * (yp.den : Int) * (xp.den : Int) := hstep.symm
  constructor
  · intro hle
    have h1 : (xp.num : Int) * (yp.den : Int) * (xp'.den : Int)
        ≤ (yp.num : Int) * (xp.den : Int) * (xp'.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.ofNat_nonneg xp'.den)
    have h2 : (xp'.num : Int) * (yp.den : Int) * (xp.den : Int)
        ≤ (yp.num : Int) * (xp'.den : Int) * (xp.den : Int) := by
      calc (xp'.num : Int) * (yp.den : Int) * (xp.den : Int)
          = (xp.num : Int) * (yp.den : Int) * (xp'.den : Int) := hstep
        _ ≤ (yp.num : Int) * (xp.den : Int) * (xp'.den : Int) := h1
        _ = (yp.num : Int) * (xp'.den : Int) * (xp.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.le_of_mul_le_mul_right h2 hpos
  · intro hle
    have h1 : (xp'.num : Int) * (yp.den : Int) * (xp.den : Int)
        ≤ (yp.num : Int) * (xp'.den : Int) * (xp.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.ofNat_nonneg xp.den)
    have h2 : (xp.num : Int) * (yp.den : Int) * (xp'.den : Int)
        ≤ (yp.num : Int) * (xp.den : Int) * (xp'.den : Int) := by
      calc (xp.num : Int) * (yp.den : Int) * (xp'.den : Int)
          = (xp'.num : Int) * (yp.den : Int) * (xp.den : Int) := hstep'
        _ ≤ (yp.num : Int) * (xp'.den : Int) * (xp.den : Int) := h1
        _ = (yp.num : Int) * (xp.den : Int) * (xp'.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.le_of_mul_le_mul_right h2 hpos'

/-- Order with the first representative fixed, lifting over the second. -/
def leAux (xp : PosDen) (y : Q) : Prop :=
  Quot.lift (fun yp : PosDen => (xp.num : Int) * (yp.den : Int) ≤ (yp.num : Int) * (xp.den : Int))
    (fun yp yp' h => propext (le_congr_right xp yp yp' h))
    y

/-- Order on ℚ (cross-multiplication; denominators are positive). -/
def le (x y : Q) : Prop :=
  Quot.lift (fun xp : PosDen => leAux xp y)
    (fun xp xp' h => by
      show leAux xp y = leAux xp' y
      exact Quot.ind (β := fun q => leAux xp q = leAux xp' q)
        (fun yp => by simp [leAux]; exact le_congr_left xp xp' yp h) y)
    x

