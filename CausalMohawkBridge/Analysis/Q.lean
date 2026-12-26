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

end Q

end CausalMohawkBridge.Analysis