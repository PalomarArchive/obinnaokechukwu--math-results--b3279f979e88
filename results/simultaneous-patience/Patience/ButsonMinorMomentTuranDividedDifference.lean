module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Tactic.Ring

/-! Exact finite simple-pole subtraction for the Nörlund divided
difference circle formula in Sós–Turán (1955), equation (8.3). -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Function Polynomial Set Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The rational partial fractions for the reciprocal nodal
polynomial on the complement of its distinct nodes. -/
theorem source_divided_difference_nodal_inv {S : Finset ι} {v : ι → ℂ}
    (hS : S.Nonempty) (hInj : Set.InjOn v S) {w : ℂ} (hw : ∀ i∈S, w≠v i) :
    (∏ i∈S, (w-v i))⁻¹ = ∑ i∈S, Lagrange.nodalWeight S v i*(w-v i)⁻¹ := by
  have h := Lagrange.eval_interpolate_not_at_node (r:=(1:ι→ℂ)) hw
  rw [Lagrange.interpolate_one hInj hS,eval_one,Lagrange.eval_nodal] at h
  simp only [Pi.one_apply,mul_one] at h
  have hP : (∏ i∈S, (w-v i))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (hw i hi))
  apply (mul_left_inj' hP).mp
  rw [inv_mul_cancel₀ hP]
  exact h.trans (mul_comm _ _)

/-- Subtracting the finitely many explicit nodal poles leaves the
actual regular divided-slope sum, not an assumed meromorphic bound. -/
theorem source_divided_difference_pole_split {S : Finset ι} {v : ι → ℂ}
    (hS : S.Nonempty) (hInj : Set.InjOn v S) (F : ℂ → ℂ) {w : ℂ}
    (hw : ∀ i∈S, w≠v i) :
    F w/(∏ i∈S, (w-v i)) =
      (∑ i∈S, Lagrange.nodalWeight S v i*F (v i)*(w-v i)⁻¹) +
      ∑ i∈S, Lagrange.nodalWeight S v i*dslope F (v i) w := by
  rw [div_eq_mul_inv,source_divided_difference_nodal_inv hS hInj hw,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [dslope_of_ne F (hw i hi),slope_def_field,div_eq_mul_inv]
  ring

theorem source_divided_difference_regular {S : Finset ι} {v : ι → ℂ} {F : ℂ → ℂ}
    {U : Set ℂ} (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ
      (fun w => ∑ i∈S, Lagrange.nodalWeight S v i*dslope F (v i) w) U := by
  intro w hw
  classical
  let g : ι → ℂ → ℂ := fun i z => Lagrange.nodalWeight S v i*dslope F (v i) z
  change AnalyticAt ℂ (fun z => ∑ i ∈ S, g i z) w
  have hg (i : ι) : AnalyticAt ℂ (g i) w := by
    exact (analyticAt_const (v := Lagrange.nodalWeight S v i)).mul ((hF w hw).dslope (v i))
  suffices H : ∀ A : Finset ι, AnalyticAt ℂ (fun z => ∑ i ∈ A, g i z) w from H S
  intro A
  induction A using Finset.induction_on with
  | empty => simpa only [sum_empty] using (analyticAt_const (v := (0:ℂ)) (x := w))
  | insert i A hi ih =>
    simp only [sum_insert hi]
    change AnalyticAt ℂ (g i + (fun z => ∑ j ∈ A, g j z)) w
    exact (hg i).add ih

end
end Patience.Sharp
end
