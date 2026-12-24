module
public import Patience.ButsonAnalyticArcs
public import Patience.ButsonAnalyticError
public import Patience.ButsonAnalyticInversion
public import Patience.ButsonAnalyticSaddleRange
public import Patience.ButsonEulerUniform
public import Patience.ButsonModulusSeries
public import Patience.SharpExternal

/-! # The source analytic estimates that still suffice for ternary friability

The remaining three hypotheses are estimates on the actual finite
friable wave: Lemma 8.5, Proposition 5.1, and Theorem 2.3 at 29/10,
for fixed polylogarithmic powers and the actual saddle. They do not
assume a representation asymptotic, positivity, or existence of triples. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- The actual archimedean singular integral (8.1). -/
def smoothSourceArchFactor (α : ℝ) : ℂ :=
  ∫ l : ℝ, smoothArchWave α l ^3 * smoothArchAngular (-2*Real.pi*l) 1

/-- The actual singular series, with its zero term set to zero. -/
def smoothSourceArithmeticFactor (N : ℕ) (α y : ℝ) : ℂ :=
  ∑' q : ℕ, smoothModulusConductor q N α y

theorem smoothSourceArithmeticFactor_eq_euler (N : ℕ) {α : ℝ}
    (ha : 2/3<α) (ha1 : α≤1) (y : ℝ)
    (hprod : Multipliable (fun p : LocalPrime => localConductorLimit p.val N p.property α y)) :
    smoothSourceArithmeticFactor N α y = (localConductorEuler N α y : ℂ) := by
  rw [smoothSourceArithmeticFactor,smoothModulusConductor_euler_tprod N ha ha1 y,
    localConductorEuler]
  exact (hprod.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm

/-- Eventual estimate in Lemma 8.5 on the completed source domain. -/
def SmoothSourceMajorEstimate (κ A : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let y := saddleCutoff κ N
    let Q := saddleCutoff A N
    let α := smoothSaddle N y
    ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
      (smoothCircleScale N y : ℂ) * smoothSourceArchFactor α *
        smoothSourceArithmeticFactor N α y‖ ≤ smoothCircleScale N y * (C * threeSmoothErrorScale κ N)

/-- Eventual pointwise estimate in Proposition 5.1 on actual minor arcs. -/
def SmoothSourceMinorPointEstimate (κ A : ℕ) (C c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let y := saddleCutoff κ N
    let Q := saddleCutoff A N
    ∀ θ ∈ smoothMinorArcs true N Q, ‖smoothCircleWave N y θ‖ ≤
      C * (friables N y).card * Q^(-c)

/-- The actual 29/10 mean-value input in Theorem 2.3. -/
def SmoothSourceMomentEstimate (κ : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let y := saddleCutoff κ N
    (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
      C * ((friables N y).card : ℝ)^((29:ℝ)/10) / N

private theorem saddleCutoff_tendsto_atTop {k : ℕ} (hk : 0<k) :
    Tendsto (saddleCutoff k) atTop atTop := by
  unfold saddleCutoff
  exact (tendsto_pow_atTop hk.ne').comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Conditional only on the three literal source wave estimates (with
constants at a fixed cutoff and arc scale), every sufficiently large N
has a positive friable ternary representation. -/
theorem ternaryFriable_of_published_arc_estimates {κ A : ℕ} (hκ : 3<κ) (hA : 0<A)
    {Cmajor Cpoint Cmoment c : ℝ} (hCpoint : 0≤Cpoint) (hc : 0<c)
    (major : SmoothSourceMajorEstimate κ A Cmajor)
    (point : SmoothSourceMinorPointEstimate κ A Cpoint c)
    (moment : SmoothSourceMomentEstimate κ Cmoment) : TernaryFriable := by
  obtain ⟨a, ha, hcompact⟩ := smoothSaddle_polylog_compact hκ
  have ha1 : a≤1 := by
    obtain ⟨N,hN⟩ := hcompact.exists
    exact hN.1.trans hN.2
  obtain ⟨bArch, BArch, hbArch, hArch⟩ := threeSmoothArchGamma_uniform (by linarith : 0<a) ha1
  obtain ⟨Y,bArith,BArith,_,hbArith,_,hArith⟩ := localConductorEuler_uniform_bounds ha ha1
  let Cminor := Cpoint^((1:ℝ)/10)*Cmoment
  let err (N : ℕ) := Cmajor*threeSmoothErrorScale κ N + Cminor*(saddleCutoff A N)^(-c/10)
  have hQ := saddleCutoff_tendsto_atTop hA
  have hy := saddleCutoff_tendsto_atTop (show 0<κ by omega)
  have hQdec : Tendsto (fun N : ℕ => (saddleCutoff A N)^(-c/10)) atTop (𝓝 0) := by
    have hn : 0 < c/10 := by positivity
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop hn).comp hQ
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err,mul_zero,zero_add] using
      ((threeSmoothErrorScale_tendsto (show 0<κ by omega)).const_mul Cmajor).add
        (hQdec.const_mul Cminor)
  have hsmall := herr.eventually_lt_const (mul_pos hbArch hbArith)
  refine ⟨κ,eventually_atTop.mp ?_⟩
  filter_upwards [hcompact,hy.eventually_ge_atTop Y,hQ.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ),major,point,moment,hsmall] with N hα hyN hQN hN hM hP hO hE
  let y := saddleCutoff κ N
  let Q := saddleCutoff A N
  let α := smoothSaddle N y
  let S := smoothCircleScale N y
  have hα0 : 2/3<α := ha.trans_le hα.1
  obtain ⟨_,hp,hb,_⟩ := hArith N α y hα.1 hα.2 hyN
  have hb' : bArith ≤ localConductorEuler N α y := hb
  have hArch' : bArch ≤ threeSmoothArchGamma α := (hArch α hα).1
  have hm : ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
      ((S * (threeSmoothArchGamma α * localConductorEuler N α y) : ℝ) : ℂ)‖ ≤
      S * (Cmajor*threeSmoothErrorScale κ N) := by
    change ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
       (S : ℂ)*smoothSourceArchFactor α*smoothSourceArithmeticFactor N α y‖ ≤ _ at hM
    rw [smoothSourceArchFactor,smoothArch_singular_eq_gamma hα0 hα.2,
      smoothSourceArithmeticFactor_eq_euler N hα0 hα.2 y hp] at hM
    simpa only [Complex.ofReal_mul,mul_assoc] using hM
  have hmin := smooth_minor_estimate_of_source_bounds N y Q Cpoint Cmoment c hQN hCpoint hP hO
  have hbound := smooth_triples_arc_error N y Q (threeSmoothArchGamma α)
    (localConductorEuler N α y) Cmajor Cminor (threeSmoothErrorScale κ N) (c/10) hm
    (by simpa only [Cminor,neg_div] using hmin)
  have hS : 0<S :=
    div_pos (pow_pos (by exact_mod_cast friable_count_pos hN y) _) (by exact_mod_cast hN)
  have hprod : bArch*bArith ≤ threeSmoothArchGamma α * localConductorEuler N α y :=
    mul_le_mul hArch' hb' hbArith.le (hbArch.le.trans hArch')
  have hreal :
      |((smoothTriples N y).card : ℝ) - S*(threeSmoothArchGamma α * localConductorEuler N α y)| ≤
        S*err N := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hbound
    simpa only [err,neg_div] using hbound
  have herror : S*err N < S*(threeSmoothArchGamma α * localConductorEuler N α y) :=
    mul_lt_mul_of_pos_left (hE.trans_le hprod) hS
  have hpos : 0<((smoothTriples N y).card : ℝ) := by
    have hh := (abs_le.mp hreal).1
    linarith
  exact (positive_triples_iff N y).mp (by exact_mod_cast hpos)

end
end Patience.Sharp
