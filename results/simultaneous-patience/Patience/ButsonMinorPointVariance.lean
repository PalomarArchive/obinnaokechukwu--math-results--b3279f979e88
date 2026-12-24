module
public import Patience.ButsonMinorPointSaddleModel
public import Patience.ButsonAnalyticSaddleRange

/-! # Variance comparison in the fixed polylogarithmic regime

The degree-one saddle-point counting proof uses φ₂ comparable to
log x log y when y is a sufficiently large fixed power of log x.
Here the actual finite variance is bounded using its exact prime
weights, the exact saddle equation, and the checked Chebyshev
range estimates. No smooth-count estimate is assumed. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

private def sweight (s : ℝ) (p : ℕ) : ℝ := log (p:ℝ)/((p:ℝ)^s-1)
private def vweight (s : ℝ) (p : ℕ) : ℝ := (log (p:ℝ))^2*(p:ℝ)^s/((p:ℝ)^s-1)^2

private theorem weightFacts {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    0<sweight s p ∧ vweight s p = sweight s p * (log (p:ℝ)*((1-(p:ℝ)^(-s))⁻¹)) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
  have ht : 1<(p:ℝ)^s := one_lt_rpow hp1 hs
  have hd := (sub_pos.mpr ht).ne'
  have hpos : (0:ℝ)<(p:ℝ)^s := by linarith
  constructor
  · exact div_pos (log_pos hp1) (sub_pos.mpr ht)
  · unfold sweight vweight
    rw [rpow_neg hp0.le]
    field_simp [hpos.ne',hd]

/-- A uniform constant multiplies log(y) times the actual saddle sum
throughout the range s≥a>0. -/
theorem friableSaddleVariance_le {y a s : ℝ} (hy : 2≤y) (ha : 0<a) (has : a≤s) :
    friableSaddleVariance y s ≤
      (1-(2:ℝ)^(-a))⁻¹ * log y * saddlePrimeSum y s := by
  let C : ℝ := (1-(2:ℝ)^(-a))⁻¹
  have hbase := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_neg_of_pos ha)
  have hC : 0<C := inv_pos.mpr (sub_pos.mpr hbase)
  have hs := ha.trans_le has
  change (∑ p ∈ saddlePrimes y, vweight s p) ≤ C * log y * ∑ p ∈ saddlePrimes y, sweight s p
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hprime,hpy⟩ := mem_saddlePrimes.mp hp
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hprime.two_le
  have hp0 : (0:ℝ)<p := by linarith
  have hpow : (p:ℝ)^(-s) ≤ (2:ℝ)^(-a) :=
    (rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg has)).trans
      (rpow_le_rpow_of_nonpos (by norm_num) hp2 (neg_nonpos.mpr ha.le))
  have hInv : (1-(p:ℝ)^(-s))⁻¹ ≤ C :=
    (inv_le_inv₀ (by linarith : 0<1-(p:ℝ)^(-s)) (sub_pos.mpr hbase)).2 (by linarith)
  obtain ⟨hw,he⟩ := weightFacts hprime hs
  rw [he,mul_comm (C*log y)]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  rw [mul_comm C]
  exact mul_le_mul (log_le_log hp0 hpy) hInv
    (inv_nonneg.mpr (by linarith)) (log_nonneg (by linarith))

/-- The upper half of the log-prime interval contributes at least
half log(y) times its actual saddle mass. -/
theorem friableSaddleVariance_ge_tail {y s : ℝ} (hy : 2≤y) (hs : 0<s) :
    log y/2 * (saddlePrimeSum y s-saddlePrimeSum (y^((1:ℝ)/2)) s) ≤
      friableSaddleVariance y s := by
  let Y := y^((1:ℝ)/2)
  have hy0 : (0:ℝ)<y := by linarith
  have hY : 0<Y := rpow_pos_of_pos hy0 _
  have hYy : Y≤y :=
    (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1:ℝ)/2≤1)).trans_eq (rpow_one _)
  have hprefix : (saddlePrimes y).filter (fun p : ℕ => (p:ℝ)≤Y) = saddlePrimes Y := by
    ext p
    simp only [Finset.mem_filter,mem_saddlePrimes]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hYy⟩,h.2⟩⟩
  have htail : saddlePrimeSum y s-saddlePrimeSum Y s =
      ∑ p ∈ (saddlePrimes y).filter (fun p : ℕ => Y<(p:ℝ)), sweight s p := by
    unfold saddlePrimeSum
    change (∑ p ∈ saddlePrimes y,sweight s p)-(∑ p ∈ saddlePrimes Y,sweight s p)=_
    rw [← hprefix, ← Finset.sum_filter_add_sum_filter_not (saddlePrimes y)
      (fun p : ℕ => (p:ℝ)≤Y) (sweight s),add_sub_cancel_left]
    simp only [not_le]
  rw [htail,Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ (saddlePrimes y).filter (fun p : ℕ => Y<(p:ℝ)),vweight s p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_⟩ := mem_saddlePrimes.mp (Finset.mem_filter.mp hp).1
      have hgt := (Finset.mem_filter.mp hp).2
      obtain ⟨hw,he⟩ := weightFacts hprime hs
      have hlog : log y/2 ≤ log (p:ℝ) := by
        have h := log_le_log hY hgt.le
        dsimp [Y] at h
        rw [log_rpow hy0] at h
        linarith
      have hlog0 : 0≤log y/2 := div_nonneg (log_nonneg (by linarith)) (by norm_num)
      have hp1 : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
      have hd : 1≤(1-(p:ℝ)^(-s))⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)))).2
          (by
            have h : 0≤(p:ℝ)^(-s) := by positivity
            simp only [one_mul]
            linarith)
      rw [he,mul_comm (log y/2)]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [mul_one] using mul_le_mul hlog hd (by norm_num) (hlog0.trans hlog)) hw.le
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      have hp0 : (0:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.pos
      exact div_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hp0.le _)) (sq_nonneg _)

/-- Genuine two-sided variance comparison at the actual saddle for
y=(log N)^κ, every fixed integer κ≥2. The small-prime contribution
is o(log N) by the checked fixed-exponent upper bound, so a positive
fraction of the mass lies at log p ≥ (log y)/2. -/
theorem friableSaddleVariance_polylog {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let s := smoothSaddle N y
      log (N:ℝ)*log y/4 ≤ friableSaddleVariance y s ∧
        friableSaddleVariance y s ≤ C*log (N:ℝ)*log y := by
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
    eventually_ge_atTop (2:ℕ),hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
    with N hY has hN hS
  let y := saddleCutoff κ N
  let s := smoothSaddle N y
  let Y := y^((1:ℝ)/2)
  have hy : 2≤y := (by norm_num : (2:ℝ)≤4).trans hY
  have hy0 : 0<y := (by norm_num : (0:ℝ)<2).trans_le hy
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlogN : 0<log (N:ℝ) := log_pos hN1
  obtain ⟨hs,he⟩ := smoothSaddle_spec hN1 hy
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
      field_simp [hk0.ne']
      ; ring
    rw [← hExp, rpow_sub hlogN,rpow_one]
  have hsmall_bound : saddlePrimeSum Y s ≤ log (N:ℝ)/2 := by
    calc
      _ ≤ saddlePrimeSum Y a :=
        (saddlePrimeSum_strictAntiOn hY2).antitoneOn ha hs has
      _ ≤ A * Y^(1-a) := saddlePrimeSum_upper_fixed ha ha1 hY2
      _ ≤ _ := by
        have hh : A*(Y^(1-a)/log (N:ℝ)) ≤ 1/2 := by rwa [hr]
        rw [← mul_div_assoc,div_le_iff₀ hlogN] at hh
        simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using hh
  change log (N:ℝ)*log y/4≤friableSaddleVariance y s ∧ _;
  constructor
  · have hh := friableSaddleVariance_ge_tail hy hs
    rw [he] at hh
    have hlogy : 0≤log y/2 := div_nonneg (log_nonneg (by linarith)) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left (show log (N:ℝ)/2 ≤ log (N:ℝ)-saddlePrimeSum Y s by linarith) hlogy
    exact (by convert hm.trans hh using 1 ; ring)
  · have hh := friableSaddleVariance_le hy ha has
    rw [he] at hh
    exact (by convert hh using 1 ; ring)

end
end Patience.Sharp
