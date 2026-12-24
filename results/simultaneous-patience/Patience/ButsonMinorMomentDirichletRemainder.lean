module
public import Patience.ButsonMinorMomentLocalRemainder
public import Patience.ButsonMinorMomentLValueLower
public import Patience.ButsonMinorPointCharacterWedgeMellin
public import Mathlib.Tactic.Linarith

/-! Montgomery–Vaughan Lemma 11.1 for genuine nonprincipal characters.
The zero list is expressed in the exact translated disk coordinates
of its proof; each zero has its actual analytic multiplicity. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem source_nonprincipal_logDeriv_remainder :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ≠1)
      (σ t : ℝ), (5:ℝ)/6≤σ → σ≤2 → χ.LFunction ((σ:ℂ)+(t:ℂ)*I)≠0 →
      let c := (3/2:ℂ)+(t:ℂ)*I
      let f := fun w => χ.LFunction (w+c)
      let U := closedBall (0:ℂ) (5/6)
      let d := MeromorphicOn.divisor f U
      let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
      (∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0) ∧
      (∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ)) ∧
      ‖logDeriv χ.LFunction ((σ:ℂ)+(t:ℂ)*I) -
        ∑ w∈S, (d w:ℂ)*((σ:ℂ)+(t:ℂ)*I-(w+c))⁻¹‖ ≤ C*Real.log ((q:ℝ)*(|t|+4)) := by
  classical
  obtain ⟨b0,hb0,hCenter⟩ := source_dirichletL_center_norm_lower
  let b := min b0 1
  have hb : 0<b := lt_min hb0 zero_lt_one
  have hb1 : b≤1 := min_le_right _ _
  let D : ℝ := 216+6/Real.log (6/5)
  have hD : 0<D := by
    dsimp [D]
    have := Real.log_pos (show (1:ℝ)<6/5 by norm_num)
    positivity
  let A := 1+Real.log (20/b)/Real.log 4
  have h4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have h20 : 0≤Real.log (20/b) :=
    Real.log_nonneg ((le_div_iff₀ hb).2 (by linarith))
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨D*A, mul_pos hD hA,?_⟩
  intro q _ χ hχ σ t hσ hσ' hσ0
  let c := (3/2:ℂ)+(t:ℂ)*I
  let f := fun w : ℂ => χ.LFunction (w+c)
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let s := (σ:ℂ)+(t:ℂ)*I
  let z : ℂ := ((σ-3/2:ℝ):ℂ)
  let T := (q:ℝ)*(|t|+4)
  let M := 10*((q:ℝ)+1)*(|t|+1)
  have hfD : Differentiable ℂ f := by
    exact (χ.differentiable_LFunction hχ).comp (differentiable_id.add_const c)
  have hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1) := fun w _ => hfD.analyticAt w
  have hfU : AnalyticOnNhd ℂ f U := fun w _ => hfD.analyticAt w
  have hcRe : c.re=3/2 := by norm_num [c,Complex.div_re]
  have hcNorm : ‖c‖≤3/2+|t| := by
    refine (norm_add_le _ _).trans_eq ?_
    norm_num [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hq : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM1 : 1≤M := by
    dsimp [M]
    nlinarith [mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (abs_nonneg t),abs_nonneg t]
  have hfM (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : ‖f w‖≤M/2 := by
    have hw1 := mem_closedBall_zero_iff.mp hw
    have hwr := abs_re_le_norm w
    have hRe : 1/2≤(w+c).re := by rw [add_re,hcRe]; linarith [neg_abs_le w.re]
    have hRe0 : 0<(w+c).re := by linarith
    have hNrm : ‖w+c‖≤5/2+|t| := by
      linarith [norm_add_le w c]
    have hM0 := smoothCharacterLFunction_norm_le_mellin χ hχ hRe0
    apply hM0.trans
    apply (div_le_iff₀ hRe0).2
    have hM0' : 0≤M/2 := by linarith
    calc
      ((q:ℝ)+1)*‖w+c‖ ≤ ((q:ℝ)+1)*(5/2+|t|) :=
        mul_le_mul_of_nonneg_left hNrm (by linarith)
      _ ≤ M/2*(1/2) := by
        dsimp [M]
        nlinarith [mul_nonneg (show 0≤(q:ℝ)+1 by linarith) (abs_nonneg t)]
      _ ≤ M/2*(w+c).re := mul_le_mul_of_nonneg_left hRe hM0'
  have h0L : b≤‖f 0‖ := (min_le_left _ _).trans (by simpa only [f,zero_add,c] using hCenter q χ t)
  have hf0 : f 0≠0 := norm_pos_iff.mp (hb.trans_le h0L)
  have hBn : 0<Real.log (M/‖f 0‖) :=
    Real.log_pos ((one_lt_div (norm_pos_iff.mpr hf0)).2 (by
      linarith [hfM 0 (mem_closedBall_self zero_le_one)]))
  have hZT : z+c=s := by
    dsimp only [z,c,s]
    push_cast
    ring
  have hz : ‖z‖≤2/3 := by
    rw [show ‖z‖=|σ-3/2| from (Complex.norm_real _).trans (Real.norm_eq_abs _)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hfz : f z≠0 := by simpa only [f,hZT,s] using hσ0
  have hL := source_local_logDeriv_remainder hM1 hf hf0
    (fun w hw => (hfM w hw).trans (by linarith)) hBn hz hfz
  have hShift (w : ℂ) : HasDerivAt (fun u : ℂ => u+c) 1 w :=
    (hasDerivAt_id w).add_const c
  have hDeriv : logDeriv f z=logDeriv χ.LFunction s := by
    have hdF := (χ.differentiable_LFunction hχ) (z+c)
    rw [show f=χ.LFunction ∘ (fun w : ℂ => w+c) from rfl,
      logDeriv_comp (x:=z) hdF (hShift z).differentiableAt,(hShift z).deriv,mul_one,hZT]
  have hDnat (w : ℂ) (hw : w∈U) : d w=(analyticOrderNatAt f w:ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfU hw]
    unfold analyticOrderNatAt
    induction analyticOrderAt f w using ENat.recTopCoe <;> simp
  have hRho (w : ℂ) (hw : w∈U) :
      d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ) := by
    rw [hDnat w hw]
    unfold analyticOrderNatAt
    rw [show f=χ.LFunction ∘ (fun u : ℂ => u+c) from rfl,
      analyticOrderAt_comp_of_deriv_ne_zero (g:=fun u : ℂ => u+c)
        (by fun_prop) (by rw [(hShift w).deriv]; exact one_ne_zero)]
  have hwNV (w : ℂ) (hw : w∈U) : analyticOrderAt f w≠⊤ :=
    hfU.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self (by norm_num)) hw (by rw [(hfD.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0]; simp)
  have hS (w : ℂ) : w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0 := by
    rw [hFin.mem_toFinset]
    constructor
    · intro hw
      have hwu := d.supportWithinDomain hw
      refine ⟨mem_closedBall_zero_iff.mp hwu,?_⟩
      by_contra hn
      apply hw
      rw [hDnat w hwu]
      simp [analyticOrderNatAt,(hfD.analyticAt w).analyticOrderAt_eq_zero.mpr hn]
    · rintro ⟨hw,hzero⟩
      have hwu : w∈U := mem_closedBall_zero_iff.mpr hw
      intro H
      have hCast : (analyticOrderNatAt f w:ℤ)=0 := (hDnat w hwu).symm.trans H
      have hOrd : analyticOrderAt f w=0 := by
        rw [← ENat.natCast_toNat (hwNV w hwu)]
        have H' : analyticOrderNatAt f w=0 := by exact_mod_cast hCast
        exact_mod_cast H'
      exact ((hfD.analyticAt w).analyticOrderAt_eq_zero.mp hOrd) hzero
  have hT : 4≤T := by
    dsimp [T]
    nlinarith [mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (abs_nonneg t),abs_nonneg t]
  have hMle : M≤20*T := by
    dsimp [M,T]
    nlinarith [mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (abs_nonneg t),abs_nonneg t]
  have hLog : Real.log (M/‖f 0‖) ≤ A*Real.log T := by
    have hT0 : 0<T := by linarith
    have hb' : 0<‖f 0‖ := norm_pos_iff.mpr hf0
    calc
      _ ≤ Real.log (20*T/b) := by
        apply Real.log_le_log (div_pos (by linarith) hb')
        gcongr
      _ = Real.log (20/b)+Real.log T := by
        rw [show (20:ℝ)*T/b=20/b*T by ring,
          Real.log_mul (div_ne_zero (by norm_num) hb.ne') hT0.ne']
      _ ≤ _ := by
        have hL4 := Real.log_le_log (by norm_num : (0:ℝ)<4) hT
        dsimp [A]
        rw [add_mul,one_mul,add_comm]
        gcongr
        exact (div_mul_cancel₀ _ h4.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hL4 (div_nonneg h20 h4.le))
  refine ⟨hS,fun w hw => hRho w (mem_closedBall_zero_iff.mpr ((hS w).mp hw).1),?_⟩
  change ‖logDeriv χ.LFunction s-∑ w∈S, (d w:ℂ)*(s-(w+c))⁻¹‖≤D*A*Real.log T
  change ‖logDeriv f z-∑ w∈S, (d w:ℂ)*(z-w)⁻¹‖≤D*Real.log (M/‖f 0‖) at hL
  rw [hDeriv] at hL
  have hTerm (w : ℂ) : s-(w+c)=z-w := by rw [← hZT]; ring
  simp_rw [hTerm]
  exact hL.trans ((mul_le_mul_of_nonneg_left hLog hD.le).trans_eq (by ring))

end
end Patience.Sharp
end
