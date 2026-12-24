module
public import Patience.ButsonMinorPointVariance

/-! # Uniform saddle variance at comparable logarithmic scales

The fixed polylog cutoff may be kept at its original y=(log N)^κ
when x varies between N^η and N. This is the comparable-log window
needed for many of the scaled arguments in the minor-arc proof. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- A smaller actual positive x has a weakly larger saddle exponent
for the same y, by the exact defining equation. -/
theorem smoothSaddle_antitone_first {x X y : ℝ} (hx : 1<x) (hX : x≤X) (hy : 2≤y) :
    smoothSaddle X y ≤ smoothSaddle x y := by
  obtain ⟨ha,he⟩ := smoothSaddle_spec (hx.trans_le hX) hy
  apply (le_smoothSaddle_iff hx hy ha).2
  exact (log_le_log (zero_lt_one.trans hx) hX).trans_eq he.symm

/-- The quantitative φ₂ bound holds simultaneously at all real
N^η≤x≤N, with the same actual cutoff y on both sides. -/
theorem friableSaddleVariance_polylog_range {κ : ℕ} (hκ : 2≤κ) {η : ℝ}
    (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ x : ℝ, (N:ℝ)^η≤x → x≤N →
        let s := smoothSaddle x y
        log x*log y/4 ≤ friableSaddleVariance y s ∧
          friableSaddleVariance y s ≤ C*log x*log y := by
  have hk2 : (2:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  let a := 1-3/(2*(κ:ℝ))
  have ha : 0<a := by
    dsimp [a]
    have hh : (3:ℝ)/(2*(κ:ℝ))<1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have ha1 : a<1 := by dsimp [a]; linarith only [div_pos (by norm_num : (0:ℝ)<3) (by positivity : 0<2*(κ:ℝ))]
  have haL : a<1-1/(κ:ℝ) := by
    dsimp [a]
    have hh : 1/(κ:ℝ)<3/(2*(κ:ℝ)) := (div_lt_div_iff₀ hk0 (by positivity)).2 (by linarith)
    linarith
  let C : ℝ := (1-(2:ℝ)^(-a))⁻¹
  let A : ℝ := C*(log 4/(1-a))
  have hC : 0<C :=
    inv_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)))
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcut : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk0).comp hlog
  have hsmall : Tendsto (fun N : ℕ => A*log (N:ℝ)^(-(1:ℝ)/4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_div] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp hlog).const_mul A)
  refine ⟨C,hC,?_⟩
  filter_upwards [hcut.eventually_ge_atTop (4:ℝ),
    smoothSaddle_eventually_lower_test (by omega : 0<κ) ha haL,
    eventually_ge_atTop (2:ℕ),hsmall.eventually_le_const (by positivity : 0<η/2)]
    with N hY has hN hS
  let y := saddleCutoff κ N
  let Y := y^((1:ℝ)/2)
  have hy : 2≤y := (by norm_num : (2:ℝ)≤4).trans hY
  have hy0 : 0<y := (by norm_num : (0:ℝ)<2).trans_le hy
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlogN : 0<log (N:ℝ) := log_pos hN1
  have hY2 : 2≤Y := by
    calc
      (2:ℝ) = (4:ℝ)^((1:ℝ)/2) := by
        rw [← sqrt_eq_rpow, ← show (2:ℝ)^2=4 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := rpow_le_rpow (by norm_num) hY (by norm_num)
  have hr : Y^(1-a)/log (N:ℝ) = log (N:ℝ)^(-(1:ℝ)/4) := by
    change (y^((1:ℝ)/2))^(1-a)/log (N:ℝ)=_
    rw [← rpow_mul hy0.le]
    dsimp [y,saddleCutoff]
    rw [← rpow_natCast,← rpow_mul hlogN.le]
    have hExp : (κ:ℝ)*(1/2*(1-a))-1 = -(1:ℝ)/4 := by
      dsimp [a]
      field_simp [hk0.ne']; ring
    rw [← hExp, rpow_sub hlogN,rpow_one]
  change ∀ x : ℝ, (N:ℝ)^η≤x → x≤N →
    log x*log y/4 ≤ friableSaddleVariance y (smoothSaddle x y) ∧
      friableSaddleVariance y (smoothSaddle x y) ≤ C*log x*log y
  intro x hx1 hx2
  let s := smoothSaddle x y
  have hx : 1<x := (one_lt_rpow hN1 hη).trans_le hx1
  have hsa : a≤s := has.trans (smoothSaddle_antitone_first hx hx2 hy)
  obtain ⟨hs,he⟩ := smoothSaddle_spec hx hy
  have hlogx : η*log (N:ℝ)≤log x := by
    have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hN1) η) hx1
    rwa [log_rpow (zero_lt_one.trans hN1)] at h
  have hsmall_bound : saddlePrimeSum Y s ≤ log x/2 := by
    calc
      _ ≤ saddlePrimeSum Y a :=
        (saddlePrimeSum_strictAntiOn hY2).antitoneOn ha hs hsa
      _ ≤ A * Y^(1-a) := saddlePrimeSum_upper_fixed ha ha1 hY2
      _ ≤ (η*log (N:ℝ))/2 := by
        have hh : A*(Y^(1-a)/log (N:ℝ)) ≤ η/2 := by rwa [hr]
        rw [← mul_div_assoc,div_le_iff₀ hlogN] at hh
        simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
      _ ≤ _ := div_le_div_of_nonneg_right hlogx (by norm_num)
  change log x*log y/4≤friableSaddleVariance y s ∧ _
  constructor
  · have hh := friableSaddleVariance_ge_tail hy hs
    rw [he] at hh
    have hlogy : 0≤log y/2 := div_nonneg (log_nonneg (by linarith)) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left (show log x/2 ≤ log x-saddlePrimeSum Y s by linarith) hlogy
    exact (by convert hm.trans hh using 1; ring)
  · have hh := friableSaddleVariance_le hy ha hsa
    rw [he] at hh
    exact (by convert hh using 1; ring)

end
end Patience.Sharp
