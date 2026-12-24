module
public import Patience.ButsonMinorPointVarianceRange

/-! # One-sided local comparison of the actual saddle main models

The published friable-count ratio uses the saddle-point main term
in Hildebrand–Tenenbaum (1986) and de la Bretèche–Tenenbaum (2005)
§5.2. In the comparable-log window, its required one-sided scaling
follows directly from the minimizing Rankin numerator and the
two-sided variance comparability. Transferring it to the actual
count still requires the separate count approximation. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The exact positive real numerator appearing in the saddle-point
asymptotic, before Gaussian/α normalization. -/
theorem friableSaddleNumerator_min {x y s : ℝ}
    (hx : 1<x) (hy : 2≤y) (hs : 0<s) :
    x^(smoothSaddle x y)*friableRealZeta y (smoothSaddle x y) ≤ x^s*friableRealZeta y s := by
  have hx0 := zero_lt_one.trans hx
  have ha := (smoothSaddle_spec hx hy).1
  have h := friableLogSaddleNumerator_min hx hy hs
  have hlog (b : ℝ) (hb : 0<b) :
      log (x^b*friableRealZeta y b) = friableLogSaddleNumerator x y b := by
    rw [log_mul (rpow_pos_of_pos hx0 _).ne' (friableRealZeta_pos y hb).ne',log_rpow hx0]
    unfold friableLogSaddleNumerator
    ring
  rw [← hlog _ ha,← hlog _ hs] at h
  exact (log_le_log_iff (mul_pos (rpow_pos_of_pos hx0 _) (friableRealZeta_pos y ha))
    (mul_pos (rpow_pos_of_pos hx0 _) (friableRealZeta_pos y hs))).1 h

/-- HT saddle main term (x^alphazeta(alpha,y)/alphasqrt{2piphi_2}). -/
def friableSaddleMainModel (x y : ℝ) : ℝ :=
  let a := smoothSaddle x y
  x^a*friableRealZeta y a/(a*√(2*π*friableSaddleVariance y a))

theorem friableSaddleMainModel_pos {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    0<friableSaddleMainModel x y := by
  let a := smoothSaddle x y
  have ha : 0<a := (smoothSaddle_spec hx hy).1
  have hz := friableRealZeta_pos y ha
  have hv := friableSaddleVariance_pos hy ha
  exact div_pos (mul_pos (rpow_pos_of_pos (zero_lt_one.trans hx) _) hz)
    (mul_pos ha (sqrt_pos.2 (mul_pos (mul_pos (by norm_num) pi_pos) hv)))

/-- Exact one-sided scale comparison of the real main terms. A square
root bound R on the variance ratio is sufficient; no Ψ approximation
is used in the theorem. -/
theorem friableSaddleMainModel_scale {x X y R : ℝ}
    (hx : 1<x) (hXX : x≤X) (hy : 2≤y) (hR : 0≤R)
    (hv : friableSaddleVariance y (smoothSaddle X y) ≤
      R^2*friableSaddleVariance y (smoothSaddle x y)) :
    friableSaddleMainModel x y ≤
      R*friableSaddleMainModel X y*(x/X)^(smoothSaddle X y) := by
  let a := smoothSaddle x y
  let A := smoothSaddle X y
  let v := friableSaddleVariance y a
  let V := friableSaddleVariance y A
  let d := a*√(2*π*v)
  let D := A*√(2*π*V)
  have hx0 := zero_lt_one.trans hx
  have hX0 := hx0.trans_le hXX
  have ha : 0<a := (smoothSaddle_spec hx hy).1
  have hA : 0<A := (smoothSaddle_spec (hx.trans_le hXX) hy).1
  have hAa : A≤a := smoothSaddle_antitone_first hx hXX hy
  have hv0 : 0<v := friableSaddleVariance_pos hy ha
  have hV0 : 0<V := friableSaddleVariance_pos hy hA
  have hd : 0<d := by dsimp [d]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hfactor : D≤R*d := by
    have hsq : √(2*π*V) ≤ R*√(2*π*v) := by
      have hh := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity : 0≤2*π))
      change √(2*π*V) ≤ _ at hh
      rw [show 2*π*(R^2*v)=R^2*(2*π*v) by ring,sqrt_mul (sq_nonneg R),sqrt_sq hR] at hh
      exact hh
    calc
      D ≤ a*(R*√(2*π*v)) := mul_le_mul hAa hsq (sqrt_nonneg _) ha.le
      _ = R*d := by dsimp [d]; ring
  have hxNum : x^a*friableRealZeta y a ≤ x^A*friableRealZeta y A :=
    friableSaddleNumerator_min hx hy hA
  have hnum0 : 0≤x^A*friableRealZeta y A :=
    mul_nonneg (rpow_nonneg hx0.le _) (friableRealZeta_pos y hA).le
  change x^a*friableRealZeta y a/d ≤ R*(X^A*friableRealZeta y A/D)*(x/X)^A
  calc
    _ ≤ x^A*friableRealZeta y A/d := div_le_div_of_nonneg_right hxNum hd.le
    _ ≤ R*(x^A*friableRealZeta y A/D) := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ hd hD).2 (by nlinarith only [mul_le_mul_of_nonneg_right hfactor hnum0])
    _ = _ := by
      rw [div_rpow hx0.le hX0.le]
      have hxp := (rpow_pos_of_pos hX0 A).ne'
      field_simp [hD.ne',hxp]

/-- If both actual counts are comparable to the true saddle main
terms, the exact model inequality transfers to the desired Ψ ratio.
The comparability hypotheses are the *counting* estimates, not the
ratio or a restatement of the pointwise minor-arc bound. -/
theorem friableCountReal_scale_of_counting {x X y R A B : ℝ}
    (hx : 1<x) (hX : x≤X) (hy : 2≤y) (hR : 0≤R) (hA : 0≤A)
    (hv : friableSaddleVariance y (smoothSaddle X y) ≤
      R^2*friableSaddleVariance y (smoothSaddle x y))
    (hxCount : friableCountReal x y≤A*friableSaddleMainModel x y)
    (hXCount : friableSaddleMainModel X y≤B*friableCountReal X y) :
    friableCountReal x y≤(A*R*B)*(x/X)^(smoothSaddle X y)*friableCountReal X y := by
  have hf := friableSaddleMainModel_scale hx hX hy hR hv
  have hscale : 0≤(x/X)^(smoothSaddle X y) :=
    rpow_nonneg (div_nonneg (zero_lt_one.trans hx).le ((zero_lt_one.trans hx).le.trans hX)) _
  calc
    _ ≤ A*(R*friableSaddleMainModel X y*(x/X)^(smoothSaddle X y)) :=
      hxCount.trans (mul_le_mul_of_nonneg_left hf hA)
    _ ≤ A*(R*(B*friableCountReal X y)*(x/X)^(smoothSaddle X y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXCount hR) hscale) hA
    _ = _ := by ring

/-- Uniform scale comparison at the actual polylog cutoff on the
comparable-log window, with no assumption about the counting errors. -/
theorem friableSaddleMainModel_polylog_scale {κ : ℕ} (hκ : 2≤κ) {η : ℝ}
    (hη : 0<η) (hη1 : η≤1) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ x : ℝ, (N:ℝ)^η≤x → x≤N →
        friableSaddleMainModel x y ≤
          R*friableSaddleMainModel N y*(x/(N:ℝ))^(smoothSaddle N y) := by
  obtain ⟨C,hC,hvar⟩ := friableSaddleVariance_polylog_range hκ hη
  let R := √(4*C/η)
  have hR : 0<R := sqrt_pos.mpr (by positivity)
  refine ⟨R,hR,?_⟩
  filter_upwards [hvar,saddleCutoff_admissible (by omega : 0<κ),eventually_ge_atTop (2:ℕ)]
    with N hNvar hy hN
  let y := saddleCutoff κ N
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hpow1 : (N:ℝ)^η≤N :=
    (rpow_le_rpow_of_exponent_le hN1.le hη1).trans_eq (rpow_one _)
  change ∀ x : ℝ, (N:ℝ)^η≤x → x≤N →
    friableSaddleMainModel x y ≤ R*friableSaddleMainModel N y*(x/(N:ℝ))^(smoothSaddle N y)
  intro x hx1 hx2
  have hx : 1<x := (one_lt_rpow hN1 hη).trans_le hx1
  have hlogx : η*log (N:ℝ)≤log x := by
    have hh := log_le_log (rpow_pos_of_pos hN0 η) hx1
    rwa [log_rpow hN0] at hh
  have hVy : 0≤log y := log_nonneg (by linarith [hy.1])
  have hcmp := mul_le_mul_of_nonneg_right hlogx hVy
  have hscale : C*log (N:ℝ)*log y ≤ R^2*(log x*log y/4) := by
    have hR2 : R^2=4*C/η := sq_sqrt (by positivity)
    rw [hR2]
    have hh := mul_le_mul_of_nonneg_left hcmp (div_nonneg hC.le hη.le)
    calc
      _ = C/η*(η*log (N:ℝ)*log y) := by field_simp [hη.ne']
      _ ≤ C/η*(log x*log y) := hh
      _ = _ := by ring
  have hV := (hNvar N hpow1 le_rfl).2
  have hv := (hNvar x hx1 hx2).1
  have hb := hV.trans (hscale.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg R)))
  exact friableSaddleMainModel_scale hx hx2 hy.1 hR.le hb

end
end Patience.Sharp
