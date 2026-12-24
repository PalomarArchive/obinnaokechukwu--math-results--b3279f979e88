module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Complete-residue rational bilinear Parseval, the orthogonality
step in Davenport's lemma used by Fouvry–Tenenbaum, Theorem 13. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem davenport_char_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change (starRingEnd ℂ) ((ZMod.toCircle x : Circle) : ℂ) =
    ((ZMod.toCircle (-x) : Circle) : ℂ)
  rw [←Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]

/-- Rational Fourier wave with genuine complete-residue coefficients
and an arbitrary reduced numerator represented by a unit. -/
def davenportResidueWave {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (b : ZMod q → ℂ) (r : ZMod q) : ℂ :=
  ∑ j : ZMod q, b j * ZMod.stdAddChar (r*u.val*j)

private theorem davenport_expand {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (b : ZMod q → ℂ) (r : ZMod q) :
    davenportResidueWave u b r * (starRingEnd ℂ) (davenportResidueWave u b r) =
      ∑ j : ZMod q, ∑ k : ZMod q,
        (b j * (starRingEnd ℂ) (b k))*ZMod.stdAddChar (r*u.val*(j-k)) := by
  simp only [davenportResidueWave,map_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,map_mul,davenport_char_conj]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
  rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

private theorem davenport_pair_orthogonality {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (j k : ZMod q) :
    (∑ r : ZMod q, ZMod.stdAddChar (r*u.val*(j-k))) = if j=k then (q:ℂ) else 0 := by
  simp only [mul_assoc, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  have hc : u.val*(j-k)=0 ↔ j=k := by
    rw [←mul_zero (u.val)]
    constructor
    · intro h
      have hh := (Units.isUnit u).mul_left_cancel h
      exact sub_eq_zero.mp hh
    · intro h
      rw [h,sub_self]
  by_cases h : j=k <;> simp [h,hc]

/-- Exact Parseval normalization for the actual rational Fourier
wave, without an L² estimate assumed. -/
theorem davenportResidueWave_parseval {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (b : ZMod q → ℂ) :
    (∑ r : ZMod q, ‖davenportResidueWave u b r‖^2) = (q:ℝ)*∑ j : ZMod q, ‖b j‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_sum]
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*(starRingEnd ℂ) z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [he,davenport_expand]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,davenport_pair_orthogonality]
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq univ j]
  simp [mul_comm]

end
end Patience.Sharp
