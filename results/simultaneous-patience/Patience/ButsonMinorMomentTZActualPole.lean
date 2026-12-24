module
public import Patience.ButsonMinorMomentTZLocalPole
public import Patience.ButsonMinorMomentDirichletRemainder

/-! The actual nonprincipal high derivatives at the right-line
center of the TZ detector.  This is the local pole expansion,
not yet a zero-detection lower bound. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Metric Real Set
open scoped Topology
noncomputable section

theorem source_tz_actual_iterated_pole_remainder :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/4 → ∀ k : ℕ,
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let f := fun w => χ.LFunction (w+c)
      let U := closedBall (0:ℂ) (5/6)
      let d := MeromorphicOn.divisor f U
      let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
      ‖iteratedDeriv k (logDeriv χ.LFunction) s -
        ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(s-(w+c))^(-1-(k:ℤ)))‖ ≤
        C*(k.factorial:ℝ)*Real.log ((q:ℝ)*(|t|+4))/(1/12:ℝ)^k := by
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
  refine ⟨D*A,mul_pos hD hA,?_⟩
  intro q _ χ hχ t η hη hη' k
  let c := (3/2:ℂ)+(t:ℂ)*I
  let f := fun w : ℂ => χ.LFunction (w+c)
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let z : ℂ := ((η-1/2:ℝ):ℂ)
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
  have hz : ‖z‖≤1/2 := by
    rw [show ‖z‖=|η-1/2| from (Complex.norm_real _).trans (Real.norm_eq_abs _)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsR : 1<s.re := by simp [s,hη]
  have hσ0 : χ.LFunction s≠0 := by
    rw [χ.LFunction_eq_LSeries hsR]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hsR
  have hfz : f z≠0 := by simpa only [f,hZT] using hσ0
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
  have hL := source_local_logDeriv_iterated_remainder hM1 hf hf0
    (fun w hw => (hfM w hw).trans (by linarith)) hBn hz hfz k
  have hDeriv (w : ℂ) :
      logDeriv f w = logDeriv χ.LFunction (w+c) := by
    have hShift : HasDerivAt (fun u : ℂ => u+c) 1 w := (hasDerivAt_id w).add_const c
    rw [show f=χ.LFunction ∘ (fun u : ℂ => u+c) from rfl,
      logDeriv_comp (x:=w) ((χ.differentiable_LFunction hχ) (w+c)) hShift.differentiableAt,
      hShift.deriv,mul_one]
  have hDe : iteratedDeriv k (logDeriv f) z=iteratedDeriv k (logDeriv χ.LFunction) s := by
    rw [show logDeriv f=(fun w => logDeriv χ.LFunction (w+c)) from funext hDeriv,
      iteratedDeriv_comp_add_const]
    exact congrArg (iteratedDeriv k (logDeriv χ.LFunction)) hZT
  change ‖iteratedDeriv k (logDeriv f) z -
        ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(z-w)^(-1-(k:ℤ)))‖ ≤
      (k.factorial:ℝ)*(D*Real.log (M/‖f 0‖))/(1/12:ℝ)^k at hL
  rw [hDe] at hL
  have hTerm (w : ℂ) : s-(w+c)=z-w := by rw [← hZT]; ring
  change ‖iteratedDeriv k (logDeriv χ.LFunction) s -
    ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(s-(w+c))^(-1-(k:ℤ)))‖ ≤
      (D*A)*(k.factorial:ℝ)*Real.log T/(1/12:ℝ)^k
  simp_rw [hTerm]
  refine hL.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (k.factorial:ℝ)*(D*(A*Real.log T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog hD.le) (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
end
