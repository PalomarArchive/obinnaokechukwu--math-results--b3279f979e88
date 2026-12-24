module
public import Patience.ButsonMinorPointCharacterWedgePositive
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Symmetry of actual real Dirichlet characters

Montgomery–Vaughan, Theorem 11.3, Case 3: the complex conjugate
of a zero of a nonprincipal real character is also a zero.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Set
open scoped Topology ComplexConjugate
noncomputable section

/-- Primitive or imprimitive quadratics have real character values at
all residues, including their zero values on nonunits. -/
theorem smoothCharacterWedge_order_two_real {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ^2=1) (a : ZMod q) : (χ a).im=0 := by
  by_cases ha : IsUnit a
  · have hp : (χ a)^2=(1:ℂ)^2 := by
      rw [← MulChar.pow_apply' χ two_ne_zero,hχ,MulChar.one_apply ha,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with h | h <;> simp [h]
  · simp [χ.map_nonunit ha]

/-- True conjugation identity on the right series half-plane, then
on the whole continuation by the identity principle. -/
theorem smoothCharacterWedge_conj {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (hR : ∀ a : ZMod q, (χ a).im=0) (s : ℂ) :
    χ.LFunction (conj s)=conj (χ.LFunction s) := by
  let F := conj ∘ χ.LFunction ∘ conj
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hF : Differentiable ℂ F := fun s =>
    differentiableAt_conj_conj_iff.mpr (hL (conj s))
  have hc (a : ZMod q) : conj (χ a)=χ a := by
    apply Complex.ext
    · simp
    · simp [hR a]
  have hEq : F =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ)<(2:ℂ).re by norm_num)] with w hw
    have hwc : 1<(conj w).re := hw
    change conj (χ.LFunction (conj w))=χ.LFunction w
    rw [DirichletCharacter.LFunction_eq_LSeries χ hwc,DirichletCharacter.LFunction_eq_LSeries χ hw,
      LSeries,LSeries,Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n=0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀,hc]
    have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have harg : (n:ℂ).arg≠Real.pi := by
      rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg hn'.le]
      exact Real.pi_ne_zero.symm
    rw [Complex.cpow_conj _ _ harg,← Complex.ofReal_natCast,Complex.conj_ofReal,Complex.conj_conj]
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (U:=Set.univ) (fun x _ => hF.analyticAt x) (fun x _ => hL.analyticAt x)
    isPreconnected_univ (mem_univ (2:ℂ)) hEq (mem_univ s)
  have hh := congrArg conj h
  simpa [F,Function.comp_def] using hh

/-- Case 3 uses two distinct conjugate zeros when the ordinate is
nonzero. The second actual zero is proved, not assumed. -/
theorem smoothCharacterWedge_conj_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (h₂ : χ^2=1) {s : ℂ}
    (hZ : χ.LFunction s=0) :
    χ.LFunction (conj s)=0 := by
  rw [smoothCharacterWedge_conj χ hχ (smoothCharacterWedge_order_two_real h₂),hZ,map_zero]

end
end Patience.Sharp
