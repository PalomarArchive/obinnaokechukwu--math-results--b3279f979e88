module
public import Patience.ButsonMinorPointCharacterWedgeZeta
public import Patience.ButsonMinorPointCharacterWedgePrincipalEuler
public import Patience.ButsonMinorMomentDirichletRemainder

/-! # Principal logarithmic-derivative upper bound in MV Lemma 11.1

The true pole term remains. The local zeros of regularized zeta are
discarded only after their exact multiplicity contributions are known
to have nonnegative real part to the right of one.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Real Filter Finset Metric Set
open scoped Topology
noncomputable section

private theorem rightSeparated_inverse_re {s r : ℂ} (h : r.re<s.re) :
    0≤((s-r)⁻¹).re := by
  rw [Complex.inv_re,Complex.sub_re]
  exact div_nonneg (sub_nonneg.mpr h.le) (Complex.normSq_nonneg _)

/-- On 1<σ≤2, retain the actual principal pole and its true ordinate.
This is the one-sided consequence of MV 11.1 needed by Cases 1 and 2. -/
theorem smoothCharacterWedge_principal_logDeriv_upper :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (σ t : ℝ), 1<σ → σ≤2 →
      (-(logDeriv (1:DirichletCharacter ℂ q).LFunction ((σ:ℂ)+(t:ℂ)*I))).re ≤
        ((((σ:ℂ)+(t:ℂ)*I)-1)⁻¹).re + C*Real.log ((q:ℝ)*(|t|+4)) := by
  classical
  obtain ⟨b0,hb0,hCenter⟩ := source_dirichletL_center_norm_lower
  let b := min (b0/2) 1
  have hb : 0<b := lt_min (by positivity) zero_lt_one
  have hb1 : b≤1 := min_le_right _ _
  let D : ℝ := 216+6/Real.log (6/5)
  let K : ℝ := 2+Real.log (8/b)/Real.log 4
  have h4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have h8 : 0≤Real.log (8/b) := Real.log_nonneg ((le_div_iff₀ hb).2 (by linarith))
  have hD : 0<D := by
    dsimp [D]
    have := Real.log_pos (show (1:ℝ)<6/5 by norm_num)
    positivity
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨D*K+1,by positivity,?_⟩
  intro q _ σ t hσ hσ'
  let c := (3/2:ℂ)+(t:ℂ)*I
  let f := fun w : ℂ => smoothWedgeZetaRegular (w+c)
  let s := (σ:ℂ)+(t:ℂ)*I
  let z : ℂ := ((σ-3/2:ℝ):ℂ)
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let B := |t|+4
  let M := 8*B^2
  have hcRe : c.re=3/2 := by norm_num [c,Complex.div_re]
  have hsRe : s.re=σ := by simp [s]
  have hs : 1<s.re := by rwa [hsRe]
  have hs1 : s-1≠0 := by
    intro h
    have hh := sub_eq_zero.mp h
    simp [hh] at hs
  have hB : (4:ℝ)≤B := by unfold B; linarith [abs_nonneg t]
  have hM1 : 1≤M := by unfold M; nlinarith
  have hWRe (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : 1/2≤(w+c).re := by
    have hw1 := mem_closedBall_zero_iff.mp hw
    rw [add_re,hcRe]
    linarith [abs_re_le_norm w, neg_abs_le w.re]
  have hfA (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : AnalyticAt ℂ f w := by
    have ha : AnalyticAt ℂ smoothWedgeZetaRegular (w+c) := by
      have hOpen : IsOpen {v : ℂ | 0<v.re} := isOpen_lt continuous_const Complex.continuous_re
      exact (DifferentiableOn.analyticOnNhd
        (fun v hv => (smoothWedgeZetaRegular_differentiableAt hv).differentiableWithinAt) hOpen)
        (w+c) (by show 0<(w+c).re; linarith [hWRe w hw])
    have hShift : AnalyticAt ℂ (fun u : ℂ => u+c) w := analyticAt_id.add analyticAt_const
    exact ha.comp (f:=fun u : ℂ => u+c) (x:=w) hShift
  have hfU : AnalyticOnNhd ℂ f U := fun w hw =>
    hfA w ((closedBall_subset_closedBall (by norm_num : (5:ℝ)/6≤1)) hw)
  have hcN : ‖c‖≤3/2+|t| := by
    refine (norm_add_le _ _).trans_eq ?_
    norm_num [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hfM (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : ‖f w‖≤M/2 := by
    have hw1 := mem_closedBall_zero_iff.mp hw
    have hRe := hWRe w hw
    have hRe0 : 0<(w+c).re := by linarith
    have hn : ‖w+c‖≤B := by unfold B; linarith [norm_add_le w c]
    have hn₁ : ‖w+c-1‖≤B := by
      unfold B
      linarith [norm_add_le w c,norm_sub_le (w+c) (1:ℂ),norm_one (α:=ℂ)]
    refine (smoothWedgeZetaRegular_norm_le hRe0).trans ?_
    have hm : ‖w+c‖*‖w+c-1‖/(w+c).re≤2*B^2 := by
      apply (div_le_iff₀ hRe0).2
      calc
        _ ≤ B*B := mul_le_mul hn hn₁ (norm_nonneg _) (by linarith)
        _ = (2*B^2)*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRe (by positivity)
    unfold M
    nlinarith
  have hc1 : 1<c.re := by rw [hcRe]; norm_num
  have hcHalf : (1:ℝ)/2 ≤ ‖c-1‖ := by
    have hh := Complex.abs_re_le_norm (c-1)
    rw [sub_re,hcRe,one_re] at hh
    norm_num at hh ⊢
    exact hh
  have hzc : b0≤‖riemannZeta c‖ := by
    have hu := hCenter 1 (1:DirichletCharacter ℂ 1) t
    rwa [DirichletCharacter.LFunction_modOne_eq] at hu
  have h0L : b≤‖f 0‖ := by
    simp only [f,zero_add,smoothWedgeZetaRegular_eq hc1,norm_mul]
    exact (min_le_left _ _).trans
      ((show b0/2=(1/2)*b0 by ring).le.trans (mul_le_mul hcHalf hzc hb0.le (by positivity)))
  have hf0 : f 0≠0 := norm_pos_iff.mp (hb.trans_le h0L)
  have hBn : 0<Real.log (M/‖f 0‖) :=
    Real.log_pos ((one_lt_div (norm_pos_iff.mpr hf0)).2 (by
      linarith [hfM 0 (mem_closedBall_self zero_le_one)]))
  have hZT : z+c=s := by unfold z c s; push_cast; ring
  have hz : ‖z‖≤2/3 := by
    rw [show ‖z‖=|σ-3/2| from (Complex.norm_real _).trans (Real.norm_eq_abs _)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hfz : f z≠0 := by
    simp only [f,hZT,smoothWedgeZetaRegular_eq hs]
    exact mul_ne_zero hs1 (riemannZeta_ne_zero_of_one_lt_re hs)
  have hRem := source_local_logDeriv_remainder hM1 hfA hf0
    (fun w hw => (hfM w hw).trans (by linarith)) hBn hz hfz
  change ‖logDeriv f z-∑ w∈S,(d w:ℂ)*(z-w)⁻¹‖≤D*Real.log (M/‖f 0‖) at hRem
  have hsum : 0≤(∑ w∈S,(d w:ℂ)*(z-w)⁻¹).re := by
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro w hw
    have hd₀ := hFin.mem_toFinset.mp hw
    have hwU := d.supportWithinDomain hd₀
    have hdN : d w=(analyticOrderNatAt f w:ℤ) := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfU hwU]
      unfold analyticOrderNatAt
      induction analyticOrderAt f w using ENat.recTopCoe <;> simp
    have hwz : f w=0 := by
      by_contra h
      apply hd₀
      rw [hdN]
      simp [analyticOrderNatAt,(hfU w hwU).analyticOrderAt_eq_zero.mpr h]
    have hwle : (w+c).re≤1 := by
      by_contra hn
      have hh := lt_of_not_ge hn
      have hne : (w+c)-1≠0 := by
        intro h
        have h' := sub_eq_zero.mp h
        simp [h'] at hh
      exact (mul_ne_zero hne (riemannZeta_ne_zero_of_one_lt_re hh))
        (by simpa [f,smoothWedgeZetaRegular_eq hh] using hwz)
    have hzwr : w.re<z.re := by rw [add_re,hcRe] at hwle; simp [z]; linarith
    rw [hdN,Complex.mul_re]
    simp only [Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]
    exact mul_nonneg (by positivity) (rightSeparated_inverse_re hzwr)
  have hDShift : logDeriv f z=logDeriv smoothWedgeZetaRegular s := by
    have hShift : HasDerivAt (fun u : ℂ => u+c) 1 z := (hasDerivAt_id z).add_const c
    have hdF : DifferentiableAt ℂ smoothWedgeZetaRegular (z+c) := by
      rw [hZT]; exact smoothWedgeZetaRegular_differentiableAt (by linarith)
    rw [show f=smoothWedgeZetaRegular ∘ (fun w : ℂ => w+c) from rfl,
      logDeriv_comp (x:=z) hdF hShift.differentiableAt,hShift.deriv,mul_one,hZT]
  have hzEq : smoothWedgeZetaRegular =ᶠ[𝓝 s] fun w => (w-1)*riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact smoothWedgeZetaRegular_eq hw
  have hDerivEq : logDeriv smoothWedgeZetaRegular s=(s-1)⁻¹+logDeriv riemannZeta s := by
    rw [(logDeriv_congr_nhds hzEq).eq_of_nhds]
    change logDeriv ((fun w : ℂ => w-1)*riemannZeta) s=(s-1)⁻¹+logDeriv riemannZeta s
    rw [logDeriv_mul (f:=fun u : ℂ => u-1) (g:=riemannZeta) s hs1 (riemannZeta_ne_zero_of_one_lt_re hs)
      (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta (sub_ne_zero.mp hs1))]
    congr 1
    change deriv (fun w : ℂ => w-1) s/(s-1)=(s-1)⁻¹
    rw [deriv_sub_const,deriv_id'',one_div]
  have hLower := (neg_le_neg hRem).trans (show -‖_‖ ≤ (_:ℂ).re from (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))
  rw [Complex.sub_re,hDShift,hDerivEq,add_re] at hLower
  have hζ : (-(logDeriv riemannZeta s)).re ≤ ((s-1)⁻¹).re+D*Real.log (M/‖f 0‖) := by
    rw [Complex.neg_re]
    linarith
  have hL : Real.log (M/‖f 0‖)≤K*Real.log B := by
    have hB0 : 0<B := by linarith
    have hLog : 0<Real.log B := (Real.log_pos (by norm_num : (1:ℝ)<4)).trans_le
      (Real.log_le_log (by norm_num) hB)
    have hRatio : 0<M/‖f 0‖ := by positivity
    refine (Real.log_le_log hRatio (div_le_div_of_nonneg_left
      (by linarith : 0≤M) hb h0L)).trans ?_
    have hh : M/b=(8/b)*B^2 := by unfold M; ring
    rw [hh,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    unfold K
    have hlg := Real.log_le_log (by norm_num : (0:ℝ)<4) hB
    have hd := mul_le_mul_of_nonneg_left hlg (div_nonneg h8 h4.le)
    rw [div_mul_cancel₀ _ h4.ne'] at hd
    nlinarith
  have hq : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLB : Real.log B≤Real.log ((q:ℝ)*B) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hq)
  have hLq : Real.log (q:ℝ)≤Real.log ((q:ℝ)*B) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) (by linarith))
  have hE := smoothCharacterWedge_principal_Euler_error (q:=q) hs
  have hEL : -Real.log (q:ℝ) ≤
      (logDeriv (1:DirichletCharacter ℂ q).LFunction s-logDeriv riemannZeta s).re :=
    (neg_le_neg hE).trans (show -‖_‖ ≤ (_:ℂ).re from (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))
  rw [Complex.sub_re] at hEL
  rw [Complex.neg_re] at hζ ⊢
  change -(logDeriv (1:DirichletCharacter ℂ q).LFunction s).re ≤ _
  have hMain := mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hLB hK.le)) hD.le
  nlinarith

end
end Patience.Sharp
