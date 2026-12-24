module
public import Patience.ButsonMinorMomentDivisorTuples
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Rational-translate Fourier divisibility, the arithmetic kernel
identity in the proof of Henriot–Hughes Proposition 4.4. -/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory
noncomputable section

private theorem unit_fourier_add_point (n : ℤ) (x a : UnitAddCircle) :
    AddCircle.fourier n (x+a) = AddCircle.fourier n x * AddCircle.fourier n a := by
  simp only [AddCircle.fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

private theorem unit_fourierCoeff_translate (f : UnitAddCircle → ℂ) (n : ℤ)
    (a : UnitAddCircle) :
    AddCircle.fourierCoeff (fun x => f (x+a)) n = AddCircle.fourier n a * AddCircle.fourierCoeff f n := by
  have hi : AddCircle.fourier n a * AddCircle.fourier (-n) a = 1 := by
    rw [← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]
  simp only [AddCircle.fourierCoeff, smul_eq_mul]
  rw [← integral_const_mul]
  rw [←integral_add_right_eq_self (fun x : UnitAddCircle => AddCircle.fourier n a *
    (AddCircle.fourier (-n) x * f x)) a]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [unit_fourier_add_point]
  calc
    _ = (AddCircle.fourier n a * AddCircle.fourier (-n) a) * (AddCircle.fourier (-n) x * f (x+a)) := by
      rw [hi,one_mul]
    _ = _ := by ring

private theorem unit_fourier_rational (q : ℕ) [NeZero q] (n : ℤ) (a : ZMod q) :
    AddCircle.fourier n (ZMod.toAddCircle a) = ZMod.stdAddChar (a*(n:ZMod q)) := by
  rw [AddCircle.fourier_apply,← map_zsmul, zsmul_eq_mul,mul_comm]
  rfl

/-- Unreduced rational translates at fixed denominator, with total
weight one. This averages over all numerators modulo q, as in the
periodic majorant used for the divisor bound. -/
def divisorTranslateAverage (q : ℕ) [NeZero q] (f : UnitAddCircle → ℂ) :
    UnitAddCircle → ℂ :=
  fun x => ∑ a : ZMod q, (q:ℂ)⁻¹ * f (x + ZMod.toAddCircle a)

/-- Summing over all numerators imposes exact Fourier divisibility. -/
theorem fourierCoeff_divisorTranslateAverage (q : ℕ) [NeZero q]
    {f : UnitAddCircle → ℂ} (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    AddCircle.fourierCoeff (divisorTranslateAverage q f) n =
      if (q:ℤ) ∣ n then AddCircle.fourierCoeff f n else 0 := by
  classical
  let F (a : ZMod q) : UnitAddCircle → ℂ :=
    fun x => (q:ℂ)⁻¹ * f (x+ZMod.toAddCircle a)
  have hF (a : ZMod q) : Integrable (F a) AddCircle.haarAddCircle :=
    (hf.comp_add_right _).const_mul _
  have he (a : ZMod q) :
      AddCircle.fourierCoeff (F a) n = (q:ℂ)⁻¹ * (AddCircle.fourier n (ZMod.toAddCircle a) * AddCircle.fourierCoeff f n) := by
    rw [←unit_fourierCoeff_translate f n]
    simp only [AddCircle.fourierCoeff, smul_eq_mul,F]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hsum : divisorTranslateAverage q f = ∑ a, F a := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [hsum]
  rw [AddCircle.fourierCoeff_sum univ F (fun a _ => hF a)]
  simp only [Finset.sum_apply,he,unit_fourier_rational,←Finset.mul_sum,←Finset.sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases h : (q:ℤ)∣n
  · simp only [ite_eq_left h]
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    rw [←mul_assoc,inv_mul_cancel₀ hq,one_mul]
  · simp [h]

/-- A denominator is encoded as its positive successor. -/
def momentTranslateTerm (d : ℕ) (f : UnitAddCircle → ℂ) : UnitAddCircle → ℂ :=
  letI : NeZero (d+1) := ⟨Nat.succ_ne_zero _⟩
  divisorTranslateAverage (d+1) f

/-- The sum of all unreduced rational translates by denominators
1 through Q, each with its reciprocal-denominator weight. -/
def momentRationalTranslate (Q : ℕ) (f : UnitAddCircle → ℂ) : UnitAddCircle → ℂ :=
  ∑ d : Fin Q, momentTranslateTerm d.val f

/-- The rational-translate kernel multiplies the Fourier coefficient
by the actual truncated divisor count of the frequency. -/
theorem fourierCoeff_momentRationalTranslate {f : UnitAddCircle → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (Q : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (momentRationalTranslate Q f) n =
      ((momentDivisors Q n.natAbs).card:ℂ) * AddCircle.fourierCoeff f n := by
  classical
  have hi (d : Fin Q) : Integrable (momentTranslateTerm d.val f) AddCircle.haarAddCircle := by
    let : NeZero (d.val+1) := ⟨Nat.succ_ne_zero _⟩
    simp only [momentTranslateTerm]
    have hsum :=
      (integrable_finsetSum' (μ := AddCircle.haarAddCircle) (s := (univ : Finset (ZMod (d.val+1))))
        (f:=fun a x => ((d.val+1:ℕ):ℂ)⁻¹ * f (x+ZMod.toAddCircle a))
        (fun a _ => (hf.comp_add_right (ZMod.toAddCircle a)).const_mul _))
    convert hsum using 1
    funext x
    rw [Finset.sum_apply]
    rfl
  have hd (d : Fin Q) :
      AddCircle.fourierCoeff (momentTranslateTerm d.val f) n =
        if d.val+1 ∣ n.natAbs then AddCircle.fourierCoeff f n else 0 := by
    let : NeZero (d.val+1) := ⟨Nat.succ_ne_zero _⟩
    have hiff : ((d.val+1:ℕ):ℤ)∣n ↔ d.val+1 ∣ n.natAbs := by
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    rw [momentTranslateTerm, fourierCoeff_divisorTranslateAverage (d.val+1) hf n]
    simp only [hiff]
  rw [momentRationalTranslate, AddCircle.fourierCoeff_sum univ _ (fun d _ => hi d)]
  simp only [Finset.sum_apply,hd,←Finset.sum_filter,momentDivisors,Finset.sum_const,nsmul_eq_mul]


/-- The published coefficient majorant is the actual divisor count
times the base kernel's L¹ mass. -/
theorem norm_fourierCoeff_momentRationalTranslate_le {f : UnitAddCircle → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (Q : ℕ) (n : ℤ) :
    ‖AddCircle.fourierCoeff (momentRationalTranslate Q f) n‖ ≤
      ((momentDivisors Q n.natAbs).card:ℝ) *
        (∫ x : UnitAddCircle, ‖f x‖ ∂AddCircle.haarAddCircle) := by
  rw [fourierCoeff_momentRationalTranslate hf,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold AddCircle.fourierCoeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [] with x
  rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe,one_mul]

end
end Patience.Sharp
