module
public import Patience.ButsonMinorMomentDavenportVariable
public import Patience.ButsonMinorPointGeometry

/-! Geometric coefficient bounds for Davenport's actual finite
prefix-completion envelope. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem rational_circle_norm_min {L a : ℕ} (hL : 0<L) (ha : a<L) :
    ‖((((a:ℝ)/(L:ℝ)):ℝ):UnitAddCircle)‖ =
      min ((a:ℝ)/L) (1-(a:ℝ)/L) := by
  let x := (a:ℝ)/(L:ℝ)
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  have hx0 : 0≤x := by positivity
  have hx1 : x<1 := (div_lt_one hl).2 (by exact_mod_cast ha)
  by_cases hx : x≤1/2
  · have ha' : |x|≤|(1:ℝ)|/2 := by simpa [abs_of_nonneg hx0] using hx
    rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 ha',abs_of_nonneg hx0]
    exact (min_eq_left (by linarith)).symm
  · have he : ((x-1:ℝ):UnitAddCircle)=x := by
      rw [AddCircle.coe_sub]
      change ((x:ℝ):UnitAddCircle) - ((1:ℝ):UnitAddCircle) = _
      rw [AddCircle.coe_period,sub_zero]
    have ha' : |x-1|≤|(1:ℝ)|/2 := by
      rw [abs_one]
      apply abs_le.mpr
      constructor <;> linarith
    change ‖(x:UnitAddCircle)‖ = min x (1-x)
    rw [←he,(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 ha',
      abs_of_nonpos (sub_nonpos.mpr hx1.le),min_eq_right (by linarith)]
    ring

private theorem prefix_coeff_as_real_phase {L : ℕ} [NeZero L] (A : ℕ) (r : ZMod L) :
    davenportPrefixCoeff A r =
      (L:ℂ)⁻¹ * ∑ j∈range A, smoothCircleChar ((j:ℝ)*(-(r.val:ℝ)/L)) := by
  unfold davenportPrefixCoeff
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  have hr : (((r.val:ℕ):ℤ):ZMod L)=r := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  conv_lhs =>
    rw [←hr,←Int.cast_natCast (R:=ZMod L) (n:=j),←Int.cast_neg,←Int.cast_mul,
      ZMod.stdAddChar_coe]
  rw [smoothCircleChar]
  push_cast
  congr 1
  ring

/-- The true completion weight is at most one at zero and has inverse
distance decay on nonzero residues. -/
theorem davenportPrefixWeight_le {L : ℕ} [NeZero L] {H : ℕ} (hH : H≤L) (r : ZMod L) :
    davenportPrefixWeight H r ≤ if r=0 then 1 else
      1 / min (r.val:ℝ) ((L:ℝ)-r.val) := by
  classical
  have hL : 0<L := NeZero.pos L
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  apply Finset.sup'_le
  intro A hA
  have hAH : A≤H := Nat.le_of_lt_succ (mem_range.mp hA)
  have hAL : (A:ℝ)≤L := by exact_mod_cast hAH.trans hH
  rw [prefix_coeff_as_real_phase,norm_mul,norm_inv,Complex.norm_natCast]
  have hsum0 := smoothCircleChar_interval_norm_le 0 A (-(r.val:ℝ)/L)
  simp only [zero_add] at hsum0
  by_cases hr : r=0
  · rw [ite_eq_left hr]
    exact (mul_le_mul_of_nonneg_left (hsum0.trans hAL) (by positivity)).trans_eq (inv_mul_cancel₀ hl.ne')
  · rw [ite_eq_right hr]
    let T : ℝ := min (r.val:ℝ) ((L:ℝ)-r.val)
    have hval : 0<r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))
    have hlt := ZMod.val_lt r
    have h₁ : (0:ℝ)<r.val := by exact_mod_cast hval
    have h₂ : (r.val:ℝ)<L := by exact_mod_cast hlt
    have hT : 0<T := lt_min h₁ (sub_pos.mpr h₂)
    have hnorm :
        ‖((((-(r.val:ℝ)/(L:ℝ)):ℝ)):UnitAddCircle)‖ = T/L := by
      rw [neg_div,AddCircle.coe_neg,norm_neg,rational_circle_norm_min hL hlt]
      dsimp [T]
      rw [show 1-(r.val:ℝ)/L = ((L:ℝ)-r.val)/L by field_simp]
      rw [min_div_div_right hl.le]
    have hgeo := smoothCircleChar_interval_norm_le_min 0 A (-(r.val:ℝ)/L)
      (by rw [hnorm]; positivity)
    simp only [zero_add] at hgeo
    refine (mul_le_mul_of_nonneg_left (hgeo.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    rw [hnorm]
    field_simp
    rfl

end
end Patience.Sharp
