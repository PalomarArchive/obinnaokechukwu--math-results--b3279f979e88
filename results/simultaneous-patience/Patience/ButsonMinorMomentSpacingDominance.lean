module
public import Patience.ButsonMinorMomentSpacingKernel

/-! A source rational-arc term is included with its literal weight
in the nonnegative integer-scale spacing kernel. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem spacing_real_sum (Q : ℕ) (X Δ : ℝ) (z : UnitAddCircle) :
    (momentSpacingKernel Q X Δ z).re =
      ∑ d : Fin Q, ∑ a : ZMod (d.val+1),
        (((d.val+1:ℕ):ℝ)⁻¹) * momentSpacingBase X Δ (z+ZMod.toAddCircle a) := by
  unfold momentSpacingKernel momentRationalTranslate
  simp only [Finset.sum_apply,Complex.re_sum,momentTranslateTerm,divisorTranslateAverage]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re]

/-- Each real term of the actual Harper kernel is nonnegative. -/
theorem momentSpacingKernel_real_nonneg (Q : ℕ) {X : ℝ} (hX : 0≤X) (Δ : ℝ)
    (z : UnitAddCircle) : 0≤(momentSpacingKernel Q X Δ z).re := by
  rw [spacing_real_sum]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by
    unfold momentSpacingBase
    split <;> positivity))

/-- The reduced source term at phase a/q+η occurs literally in the
kernel with cutoff Δ and denominator cap Q. There is no need to add
coprimality here: the harmonic kernel includes every residue. -/
theorem momentSpacingKernel_dominates_arc {q Q : ℕ} (hq : 0<q) (hqQ : q≤Q)
    (a : ℕ) {X Δ η : ℝ} (hX : 0≤X) (hη : |η|≤Δ) (hΔ : Δ≤1/2) :
    1/((q:ℝ)*(1+X*|η|)) ≤
      (momentSpacingKernel Q X Δ (((a:ℝ)/(q:ℝ)+η:ℝ):UnitAddCircle)).re := by
  classical
  let d : Fin Q := ⟨q-1,by omega⟩
  let j : ZMod (d.val+1) := -(a:ZMod (d.val+1))
  let z : UnitAddCircle := (((a:ℝ)/(q:ℝ)+η:ℝ):UnitAddCircle)
  let F (i : Fin Q) (b : ZMod (i.val+1)) : ℝ :=
    (((i.val+1:ℕ):ℝ)⁻¹)*momentSpacingBase X Δ (z+ZMod.toAddCircle b)
  have hF (i : Fin Q) (b : ZMod (i.val+1)) : 0≤F i b := by
    unfold F momentSpacingBase
    split <;> positivity
  have hd : d.val+1=q := by dsimp [d]; omega
  have hz : z+ZMod.toAddCircle j=(η:UnitAddCircle) := by
    change z+ZMod.toAddCircle (-(a:ZMod (d.val+1)))=(η:UnitAddCircle)
    rw [map_neg,ZMod.toAddCircle_natCast,hd]
    simp only [z,AddCircle.coe_add]
    abel
  have hn : ‖(η:UnitAddCircle)‖=|η| :=
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 (by simpa using hη.trans hΔ)
  change _≤(momentSpacingKernel Q X Δ z).re
  rw [spacing_real_sum]
  change _≤∑ i : Fin Q,∑ b : ZMod (i.val+1), F i b
  calc
    _ = F d j := by
      dsimp only [F]
      rw [hz,hd,momentSpacingBase,hn,ite_eq_left hη]
      simp [one_div,mul_inv_rev, mul_comm]
    _ ≤ ∑ b : ZMod (d.val+1), F d b := single_le_sum (fun b _ => hF d b) (mem_univ _)
    _ ≤ _ := by
      let G (i : Fin Q) : ℝ := ∑ b : ZMod (i.val+1), F i b
      change G d ≤ ∑ i : Fin Q, G i
      exact single_le_sum (f:=G) (fun i _ => sum_nonneg (fun b _ => hF i b)) (mem_univ d)

end
end Patience.Sharp
