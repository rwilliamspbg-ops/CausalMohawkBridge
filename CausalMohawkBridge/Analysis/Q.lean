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

/-- The rationals, as a quotient of positive-denominator pairs. -/
def Q := Quot rel

namespace Q

/-- Embedding of an integer `n` as `n / 1`. -/
def ofInt (n : Int) : Q := Quot.mk rel ⟨n, 1, by decide⟩

/-- Embedding of a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : Q := ofInt (n : Int)

end Q

end CausalMohawkBridge.Analysis