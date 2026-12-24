module
public import Patience.ButsonMinorPointCharacterWedgeRectangle
public import Patience.ButsonMajorPerronPolylogRange

/-! # Exact saddle gap and feasible widths for the common Harper rectangle -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The exact uniform upper test in the existing polylogarithmic saddle
window proof, exposing its previous existential upper witness. -/
theorem smoothSaddle_polylog_window_upper_exact {κ : ℕ} (hκ : 8≤κ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, (N:ℝ)^δ≤x → x≤N →
      smoothSaddle x (saddleCutoff κ N)≤1-1/(2*(κ:ℝ)) := by
  have hk8 : (8:ℝ)≤κ := by exact_mod_cast hκ
  let b := 1-1/(2*(κ:ℝ))
  have hb1 : b<1 := sub_lt_self _ (by positivity)
  have hb : 0<b := sub_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))
  let C := (1-(2:ℝ)^(-b))⁻¹ * (log 4/(1-b))
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun n : ℕ => C*(log (n:ℝ))^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp hlog).const_mul C
  filter_upwards [saddleCutoff_admissible (by omega : 0<κ),
    eventually_ge_atTop (2:ℕ),hE.eventually_lt_const hδ] with N hY hN hsmall x hx₁ _
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ : (0:ℝ)<N := zero_lt_one.trans hN₁
  have hx : 1<x := (one_lt_rpow hN₁ hδ).trans_le hx₁
  have hL := log_pos hN₁
  let y := saddleCutoff κ N
  have hh : δ*log (N:ℝ)≤log x := by
    have hh := log_le_log (rpow_pos_of_pos hN₀ δ) hx₁
    rw [log_rpow hN₀] at hh
    exact hh
  have hp : y^(1-b)/log (N:ℝ)=(log (N:ℝ))^(-(1/2):ℝ) := by
    unfold y saddleCutoff
    rw [← rpow_natCast,← rpow_mul hL.le]
    have H := rpow_sub hL ((κ:ℝ)*(1-b)) 1
    rw [rpow_one] at H
    rw [← H]
    congr 1
    unfold b
    field_simp
    ring
  have hprime : saddlePrimeSum y b < log x := by
    refine (saddlePrimeSum_upper_fixed hb hb1 hY.1).trans_lt (?_ : C*y^(1-b)<log x)
    apply lt_of_lt_of_le _ hh
    rw [← div_lt_iff₀ hL, mul_div_assoc, hp]
    exact hsmall
  change smoothSaddle x y≤b
  by_contra! h
  have he := (saddlePrimeSum_strictAntiOn hY.1) hb (smoothSaddle_spec hx hY.1).1 h
  rw [(smoothSaddle_spec hx hY.1).2] at he
  exact lt_asymm he hprime

/-- The explicit logarithmic Harper width parameter fits both the checked
complex wedge and the primitive real-gap scale eventually in κ. -/
theorem smoothHarper_cutoff2001_width_parameter {K a g : ℝ}
    (hK : 0<K) (ha : 0<a) (hg : 0<g) (κmin : ℕ) :
    ∀ᶠ κ : ℕ in atTop,
      let c := 80+8*log (K*((κ:ℝ)+1))
      κmin≤κ ∧ 0<c ∧ (5*c/4)*18015<a*(κ:ℝ) ∧ (5*c/4)*2001<g*(κ:ℝ) := by
  let B := max ((5/4)*18015/a) ((5/4)*2001/g)
  let D := 1+B*(80+16*√(2*K))
  have hB : 0<B := (by positivity : 0<(5/4)*18015/a).trans_le (le_max_left _ _)
  have hD : 1≤D := by unfold D; linarith [mul_nonneg hB.le (by positivity : 0≤80+16*√(2*K))]
  have hCast := (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop κmin,hCast.eventually_ge_atTop (1:ℝ),
    hCast.eventually_ge_atTop (1/K),hCast.eventually_ge_atTop (D^2)] with κ hmin hk hKκ hDκ
  dsimp only
  let k := (κ:ℝ)
  let c := 80+8*log (K*(k+1))
  have hk' : 1≤k := hk
  have hPos : 0≤k := by linarith
  have hbase : 1≤K*(k+1) := by
    have hh := (div_le_iff₀ hK).mp hKκ
    nlinarith
  have hc : 0<c := by unfold c; linarith [log_nonneg hbase]
  have hR : 0≤√(2*K) := sqrt_nonneg _
  have hRt : 1≤√k := by simpa only [sqrt_one] using sqrt_le_sqrt hk'
  have hDs : D≤√k := (Real.le_sqrt (by linarith) hPos).mpr hDκ
  have hlogs : log (K*(k+1))≤2*√(2*K)*√k := by
    have h := log_le_rpow_div (x:=K*(k+1)) (by positivity) (show (0:ℝ)<1/2 by norm_num)
    rw [← sqrt_eq_rpow] at h
    have hs : √(K*(k+1))≤√(2*K)*√k := by
      rw [← sqrt_mul (by positivity : 0≤2*K)]
      apply sqrt_le_sqrt
      nlinarith
    linarith
  have hcx : c≤(80+16*√(2*K))*√k := by
    unfold c
    nlinarith
  have hBck : B*c<k := by
    have hh := mul_le_mul_of_nonneg_left hcx hB.le
    have ht : (D-1)*√k<D*√k := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have hD' : D*√k≤k := by
      calc
        _ ≤ √k*√k := mul_le_mul_of_nonneg_right hDs (sqrt_nonneg _)
        _ = k := Real.mul_self_sqrt hPos
    have hmid : B*((80+16*√(2*K))*√k)<D*√k := by
      convert ht using 1
      unfold D
      ring
    exact hh.trans_lt (hmid.trans_le hD')
  refine ⟨hmin,hc,?_,?_⟩
  · have hh : (5/4)*18015/a*c<k := (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le).trans_lt hBck
    have hh' : ((5/4)*18015*c)/a<k := by convert hh using 1; ring
    have h := (div_lt_iff₀ ha).mp hh'
    nlinarith
  · have hh : (5/4)*2001/g*c<k := (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le).trans_lt hBck
    have hh' : ((5/4)*2001*c)/g<k := by convert hh using 1; ring
    have h := (div_lt_iff₀ hg).mp hh'
    nlinarith

end
end Patience.Sharp
