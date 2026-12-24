module
public import Patience.ButsonMinorPointCharacterRealGap
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Inducing a character preserves actual zero multiplicities on
the positive half-plane, not merely the zero set. -/

@[expose] public section
namespace Patience.Sharp
open Complex Real

theorem source_dirichletL_primitive_multiplicity {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    analyticOrderNatAt χ.LFunction s=analyticOrderNatAt χ.primitiveCharacter.LFunction s := by
  let _ : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let ψ := χ.primitiveCharacter
  have hp : ψ≠1 := by
    intro h
    exact hχ (by rw [← χ.changeLevel_primitiveCharacter,(show χ.primitiveCharacter=1 from h),DirichletCharacter.changeLevel_one])
  let E (z : ℂ) := ∏ p ∈ q.primeFactors, (1-ψ p*(p:ℂ)^(-z))
  have hFac : χ.LFunction = fun z => ψ.LFunction z*E z := by
    funext z
    have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ
      (s:=z) (Or.inl hp)
    change (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter).LFunction z =
      ψ.LFunction z*E z at h
    rwa [χ.changeLevel_primitiveCharacter] at h
  have hE0 : E s≠0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hpS
    have hpr := Nat.prime_of_mem_primeFactors hpS
    have hn : ‖(p:ℂ)^(-s)‖<1 := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
        (show (0:ℝ)<p by exact_mod_cast hpr.pos),Complex.neg_re]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_neg_of_pos hs)
    have hlt : ‖ψ p*(p:ℂ)^(-s)‖<1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans_lt hn
    intro hh
    rw [← (sub_eq_zero.mp hh),norm_one] at hlt
    exact (lt_irrefl _) hlt
  have hE : Differentiable ℂ E := by
    apply Differentiable.fun_finsetProd
    intro p hpS
    have hp0 : (p:ℂ)≠0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hpS).ne_zero
    have hP : Differentiable ℂ (fun z : ℂ => (p:ℂ)^(-z)) :=
      (differentiable_id.neg).const_cpow (Or.inl hp0)
    exact Differentiable.sub (differentiable_const _) (hP.const_mul _)
  unfold analyticOrderNatAt
  rw [hFac,analyticOrderAt_fun_mul ((ψ.differentiable_LFunction hp).analyticAt s)
    (hE.analyticAt s),(hE.analyticAt s).analyticOrderAt_eq_zero.mpr hE0,add_zero]

end Patience.Sharp
end
