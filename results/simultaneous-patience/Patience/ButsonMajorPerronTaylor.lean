module
public import Patience.ButsonMajorPerronTaylorBounds
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.RealDeriv

/-! # The fourth-order remainder of Drappeau–Shao's central Perron Taylor step -/

@[expose] public section
namespace Patience.Sharp
open Set Finset
noncomputable section

private theorem deriv_comp_perron_line {g : ℂ → ℂ} {g' a v : ℂ} {t : ℝ}
    (h : HasDerivAt g g' (a+(t:ℂ)*v)) :
    HasDerivAt (fun u : ℝ => g (a+(u:ℂ)*v)) (g'*v) t := by
  have hlin : HasDerivAt (fun u : ℝ => a+(u:ℂ)*v) v t := by
    have h₀ : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (hasDerivAt_const t a).add (h₀.mul_const v) using 1
    simp
  have H := (h.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt
  simpa [ContinuousLinearMap.smulRight_apply,Function.comp_def,mul_comm] using H.hasDerivAt

private theorem continuous_perron_fourth_line {a : ℝ} {v : ℂ}
    (ha : 0<a) (hv : v.re=0) (y : ℝ) :
    Continuous (fun t : ℝ => smoothPerronLogFourth y ((a:ℂ)+(t:ℂ)*v)) := by
  unfold smoothPerronLogFourth
  apply continuous_finsetSum
  intro p hp
  apply continuous_iff_continuousAt.mpr
  intro t
  let r (u : ℝ) := smoothPerronGeo p ((a:ℂ)+(u:ℂ)*v)
  have hr : Continuous r := by unfold r smoothPerronGeo; fun_prop
  have hd : 1-r t ≠ 0 := by
    intro he
    have h := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1
      (z := (a:ℂ)+(t:ℂ)*v) (by simpa [Complex.add_re,Complex.mul_re,hv] using ha)
    change ‖r t‖ < 1 at h
    rw [← sub_eq_zero.mp he,norm_one] at h
    exact (lt_irrefl _) h
  have hden : Continuous (fun u => (1-r u)^4) := by fun_prop
  have hnum : Continuous (fun u => (Real.log (p:ℝ):ℂ)^4*r u*(1+4*r u+(r u)^2)) := by fun_prop
  exact hnum.continuousAt.div hden.continuousAt (pow_ne_zero _ hd)

/-- Published cubic Taylor polynomial on either of the vertical rays
through the positive real saddle, with the fourth-order remainder. -/
theorem smoothPerronLog_vertical_taylor {a b y : ℝ} {v : ℂ}
    (hb : 0<b) (ha : b≤a) (hv : v.re=0) (hv₁ : ‖v‖=1)
    {t : ℝ} (ht : 0≤t) :
    ‖smoothPerronLog y ((a:ℂ)+(t:ℂ)*v) -
      (smoothPerronLog y (a:ℂ) +
        ((t:ℂ)*v)*smoothPerronLogSlope y (a:ℂ) +
        ((t:ℂ)*v)^2/2*(smoothPerronRealVariance y a : ℂ) +
        ((t:ℂ)*v)^3/6*smoothPerronLogThird y (a:ℂ))‖ ≤
      ((6/(1-(2:ℝ)^(-b))^2)*(Real.log y)^2*smoothPerronRealVariance y a)*t^4/6 := by
  let z (u : ℝ) := (a:ℂ)+(u:ℂ)*v
  let f (u : ℝ) := smoothPerronLog y (z u)
  let f₁ (u : ℝ) := smoothPerronLogSlope y (z u)*v
  let f₂ (u : ℝ) := smoothPerronLogCurvature y (z u)*v^2
  let f₃ (u : ℝ) := smoothPerronLogThird y (z u)*v^3
  let f₄ (u : ℝ) := smoothPerronLogFourth y (z u)*v^4
  have hza (u : ℝ) : 0<(z u).re := by
    simpa [z,Complex.add_re,Complex.mul_re,hv] using hb.trans_le ha
  have D₀ (u : ℝ) : HasDerivAt f (f₁ u) u :=
    deriv_comp_perron_line (smoothPerronLog_hasDerivAt y (hza u))
  have D₁ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    convert (deriv_comp_perron_line (smoothPerronLogSlope_hasDerivAt y (hza u))).mul_const v using 1
    unfold f₂
    ring
  have D₂ (u : ℝ) : HasDerivAt f₂ (f₃ u) u := by
    convert (deriv_comp_perron_line (smoothPerronLogCurvature_hasDerivAt y (hza u))).mul_const (v^2) using 1
    unfold f₃
    ring
  have D₃ (u : ℝ) : HasDerivAt f₃ (f₄ u) u := by
    convert (deriv_comp_perron_line (smoothPerronLogThird_hasDerivAt y (hza u))).mul_const (v^3) using 1
    unfold f₄
    ring
  have H₁ : iteratedDeriv 1 f = f₁ := by
    rw [iteratedDeriv_succ (n:=0),iteratedDeriv_zero]
    exact funext fun u => (D₀ u).deriv
  have H₂ : iteratedDeriv 2 f = f₂ := by
    rw [iteratedDeriv_succ (n:=1),H₁]
    exact funext fun u => (D₁ u).deriv
  have H₃ : iteratedDeriv 3 f = f₃ := by
    rw [iteratedDeriv_succ (n:=2),H₂]
    exact funext fun u => (D₂ u).deriv
  have H₄ : iteratedDeriv 4 f = f₄ := by
    rw [iteratedDeriv_succ (n:=3),H₃]
    exact funext fun u => (D₃ u).deriv
  have hdiff : ContDiff ℝ (4:ℕ) f := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro k hk
      interval_cases k
      · simpa only [iteratedDeriv_zero] using continuous_iff_continuousAt.mpr
          (fun u => (D₀ u).continuousAt)
      · rw [H₁]; exact continuous_iff_continuousAt.mpr (fun u => (D₁ u).continuousAt)
      · rw [H₂]; exact continuous_iff_continuousAt.mpr (fun u => (D₂ u).continuousAt)
      · rw [H₃]; exact continuous_iff_continuousAt.mpr (fun u => (D₃ u).continuousAt)
      · rw [H₄]; exact (continuous_perron_fourth_line (hb.trans_le ha) hv y).mul continuous_const
    · intro k hk
      interval_cases k
      · simpa only [iteratedDeriv_zero] using (show Differentiable ℝ f from
          fun u => (D₀ u).differentiableAt)
      · rw [H₁]; exact fun u => (D₁ u).differentiableAt
      · rw [H₂]; exact fun u => (D₂ u).differentiableAt
      · rw [H₃]; exact fun u => (D₃ u).differentiableAt
  let S := Icc (0:ℝ) (t+1)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by linarith)
  have htS : t∈S := ⟨ht,by linarith⟩
  have h0S : (0:ℝ)∈S := ⟨le_rfl,by linarith⟩
  have hwithin (k : ℕ) (hk : k≤4) {u : ℝ} (hu : u∈S) :
      iteratedDerivWithin k f S u = iteratedDeriv k f u :=
    iteratedDerivWithin_eq_iteratedDeriv hS (hdiff.contDiffAt.of_le (by exact_mod_cast hk)) hu
  let K := (6/(1-(2:ℝ)^(-b))^2)*(Real.log y)^2*smoothPerronRealVariance y a
  have hK (u : ℝ) (hu : u∈S) : ‖iteratedDerivWithin 4 f S u‖≤K := by
    rw [hwithin 4 le_rfl hu,H₄]
    unfold f₄
    rw [norm_mul,norm_pow,hv₁,one_pow,mul_one]
    have he : z u = (a:ℂ)+((u*v.im:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [z,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,hv]
    rw [he]
    exact smoothPerronLogFourth_vertical_bound hb ha _
  have hTaylor := taylor_mean_remainder_bound (n:=3) (C:=K)
    (a:=0) (b:=t+1) (x:=t) (f:=f) (by exact hdiff.contDiffOn) htS hK
  have hz0 : z 0 = (a:ℂ) := by simp [z]
  rw [taylorWithinEval_succ (n:=2),taylorWithinEval_succ (n:=1),taylorWithinEval_succ (n:=0),
    taylor_within_zero_eval,hwithin 3 (by decide) h0S,hwithin 2 (by decide) h0S,
    hwithin 1 (by decide) h0S,H₁,H₂,H₃] at hTaylor
  unfold f f₁ f₂ f₃ at hTaylor
  rw [hz0,smoothPerronLogCurvature_ofReal y (hb.trans_le ha)] at hTaylor
  norm_num [Nat.factorial,Complex.real_smul] at hTaylor
  convert hTaylor using 1
  · congr 1
    unfold z
    ring

/-- The exponent used in the source saddle integral, with its actual log branch. -/
def smoothPerronPhase (x y : ℝ) (s : ℂ) : ℂ :=
  s*(Real.log x:ℂ) + smoothPerronLog y s

theorem smoothPerronPhase_exp (x y : ℝ) {s : ℂ} (hs : 0<s.re) :
    Complex.exp (smoothPerronPhase x y s) =
      Complex.exp (s*(Real.log x:ℂ))*smoothPerronEuler y s := by
  rw [smoothPerronPhase,Complex.exp_add,smoothPerronLog_exp y hs]

/-- The linear term cancels at the actual saddle. The bound applies
to both signs of the imaginary coordinate through the unit direction. -/
theorem smoothPerronPhase_saddle_taylor {x y b : ℝ} (hx : 1<x) (hy : 2≤y)
    (hb : 0<b) (ha : b≤smoothSaddle x y) {v : ℂ} (hv : v.re=0) (hv₁ : ‖v‖=1)
    {t : ℝ} (ht : 0≤t) :
    let a := smoothSaddle x y
    ‖smoothPerronPhase x y ((a:ℂ)+(t:ℂ)*v) -
      (smoothPerronPhase x y (a:ℂ) +
        ((t:ℂ)*v)^2/2*(smoothPerronRealVariance y a : ℂ) +
        ((t:ℂ)*v)^3/6*smoothPerronLogThird y (a:ℂ))‖ ≤
      ((6/(1-(2:ℝ)^(-b))^2)*(Real.log y)^2*smoothPerronRealVariance y a)*t^4/6 := by
  dsimp only
  have H := smoothPerronLog_vertical_taylor hb ha hv hv₁ ht (y := y)
  have hs := smoothSaddle_spec hx hy
  rw [smoothPerronLogSlope_ofReal y hs.1, hs.2] at H
  convert H using 1
  congr 1
  unfold smoothPerronPhase
  ring

end
end Patience.Sharp
