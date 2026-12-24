module
public import Patience.ButsonMinorMomentCount
public import Patience.ButsonAnalyticSaddle
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/-! An elementary lower bound for the actual polylogarithmically friable
count, from the small-prime product argument in Hildebrand–Tenenbaum §1.
This suffices for the density loss in the degree-one low-value moment. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

private theorem polylog_count_lower_scalar {κ N : ℕ} (hκ : 4≤κ)
    (hN : 0<N) (hL : 8*(κ:ℝ)≤log (N:ℝ)) (hl : 1≤log (log (N:ℝ)))
    (hlogsmall : (κ:ℝ)^2 * log (log (N:ℝ)) ≤ log (N:ℝ)) :
    (N:ℝ)^(1-4/(κ:ℝ)) ≤ (friables N ((log (N:ℝ))^κ)).card := by
  let L := log (N:ℝ)
  let l := log L
  let B := ⌊L^κ⌋₊
  let d := (κ:ℝ)*l
  let r := ⌊L/d⌋₊
  let m := Nat.primeCounting B
  change 8*(κ:ℝ)≤L at hL
  change 1≤l at hl
  change (κ:ℝ)^2*l≤L at hlogsmall
  have hκ4 : (4:ℝ)≤κ := by exact_mod_cast hκ
  have hκ0 : (0:ℝ)<κ := by linarith
  have hL1 : 1≤L := by linarith
  have hLp : 0<L := by linarith
  have hLp' : L≤L^κ := by simpa only [pow_one] using
    (pow_le_pow_right₀ hL1 (show 1≤κ by omega) : L^1≤L^κ)
  have hB2 : (4:ℝ)≤B := by
    change (4:ℝ)≤⌊L^κ⌋₊
    exact_mod_cast (Nat.le_floor_iff' (by decide : (4:ℕ)≠0)).mpr
      (by exact_mod_cast (show (4:ℝ)≤L^κ from (by linarith : (4:ℝ)≤L).trans hLp'))
  have hBpos : (0:ℝ)<B := by linarith
  have hBhi : (B:ℝ)≤L^κ := Nat.floor_le (by positivity)
  have hBlo : L^κ/2≤(B:ℝ) := by
    change L^κ/2≤(⌊L^κ⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one (L^κ), show (2:ℝ)≤L^κ from (by linarith : (2:ℝ)≤L).trans hLp']
  have hlogB : log (B:ℝ) ≤ d := by
    rw [show d = log (L^κ) by simp [d,l,Real.log_pow]]
    exact log_le_log hBpos hBhi
  have hlogB0 : 0<log (B:ℝ) := log_pos (by linarith)
  have hd : 0<d := mul_pos hκ0 (by linarith)
  have hd1 : 1≤d := one_le_mul_of_one_le_of_one_le (by linarith) hl
  have hrhi : (r:ℝ)≤L/d := Nat.floor_le (div_nonneg hLp.le hd.le)
  have hrlo : L/d<(r:ℝ)+1 := Nat.lt_floor_add_one _
  have hrL : (r:ℝ)≤L :=
    hrhi.trans ((div_le_iff₀ hd).2 (by nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hd1)]))
  have hBfit : B^r≤N := by
    have hx : (B:ℝ)^r≤N := (log_le_log_iff (pow_pos hBpos _) (by exact_mod_cast hN)).mp (by
      rw [Real.log_pow]
      change (r:ℝ)*log (B:ℝ) ≤ L
      exact (mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)).trans ((le_div_iff₀ hd).1 hrhi))
    exact_mod_cast hx
  have hklog : 8*d≤L^2 := by
    change 8*((κ:ℝ)*l)≤L^2
    have h := mul_le_mul hL (Real.log_le_self hLp.le) (by linarith : 0≤l)
      hLp.le
    linarith
  have hepow : L^(κ-2)*L^2=L^κ := by rw [←pow_add,show κ-2+2=κ by omega]
  have hhalf : (1/2:ℝ)≤log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hm : 2*L^(κ-2)≤(m:ℝ) := by
    refine ((le_div_iff₀ hlogB0).2 ?_).trans
      (Chebyshev.pi_ge_of_four_le (by exact_mod_cast hB2))
    calc
      _ ≤ 2*L^(κ-2)*d := mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ ≤ L^κ/4 := by
        have h := mul_le_mul_of_nonneg_left hklog (show 0≤L^(κ-2) by positivity)
        nlinarith only [h,hepow]
      _ ≤ (B:ℝ)*log 2 := by
        have h := mul_le_mul hBlo hhalf (by norm_num : (0:ℝ)≤1/2) hBpos.le
        nlinarith only [h]
  have hLp'' : L≤L^(κ-2) := by simpa only [pow_one] using
    (pow_le_pow_right₀ hL1 (show 1≤κ-2 by omega) : L^1≤L^(κ-2))
  have hrm : r≤m := by exact_mod_cast (show (r:ℝ)≤m by linarith)
  have hbase : L^(κ-2)≤((m+1-r:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : r≤m+1),Nat.cast_add,Nat.cast_one]
    linarith
  have hrFac : (r.factorial:ℝ)≤L^r :=
    (by exact_mod_cast Nat.factorial_le_pow r : (r.factorial:ℝ)≤(r:ℝ)^r).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL _)
  have hrFac0 : (0:ℝ)<r.factorial := by exact_mod_cast r.factorial_pos
  have hchoose : (L^(κ-3))^r≤(m.choose r:ℝ) := by
    refine ((le_div_iff₀ hrFac0).2 ?_).trans (Nat.pow_le_choose r m)
    calc
      _ ≤ (L^(κ-3))^r*L^r := mul_le_mul_of_nonneg_left hrFac (by positivity)
      _ = (L^(κ-2))^r := by
        rw [←mul_pow,←pow_succ,show κ-3+1=κ-2 by omega]
      _ ≤ (((m+1-r:ℕ):ℝ))^r := pow_le_pow_left₀ (by positivity) hbase _
  have hmain : (N:ℝ)^(1-4/(κ:ℝ)) ≤ (L^(κ-3))^r := by
    refine (log_le_log_iff (rpow_pos_of_pos (by exact_mod_cast hN) _) (by positivity)).mp ?_
    rw [log_rpow (by exact_mod_cast hN),Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 3≤κ)]
    change (1-4/(κ:ℝ))*L ≤ (r:ℝ)*((κ-3)*l)
    have hr' : L≤((r:ℝ)+1)*d := (div_le_iff₀ hd).1 hrlo.le
    have hh' : ((κ:ℝ)-3)*d≤L := by
      have ht : ((κ:ℝ)-3)*d≤(κ:ℝ)^2*l := by
        dsimp [d]
        nlinarith only [mul_nonneg (show (0:ℝ)≤3*(κ:ℝ) by positivity) (show 0≤l by linarith)]
      exact ht.trans hlogsmall
    refine le_of_mul_le_mul_right ?_ hκ0
    have hM := mul_le_mul_of_nonneg_left hr' (show 0≤(κ:ℝ)-3 by linarith)
    have hcancel : ((1-4/(κ:ℝ))*L)*(κ:ℝ) = ((κ:ℝ)-4)*L := by field_simp
    dsimp only [d] at hM hh'
    rw [hcancel]
    nlinarith only [hM,hh']
  exact hmain.trans (hchoose.trans (by
    exact_mod_cast (friables_prime_choose_le hBhi hBfit)))

/-- A reusable near-linear lower bound on the number of positive
log-power-friable numbers, with explicit exponent loss. -/
theorem friables_polylog_power_lower {κ : ℕ} (hκ : 4≤κ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1-4/(κ:ℝ)) ≤ (friables N ((log (N:ℝ))^κ)).card := by
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hL
  have hκ0 : (0:ℝ)<(κ:ℝ)^2 := pow_pos (by exact_mod_cast (show 0<κ by omega)) _
  have hs := (Asymptotics.isLittleO_iff.mp (Real.isLittleO_log_id_atTop.comp_tendsto hL))
    (inv_pos.mpr hκ0)
  filter_upwards [eventually_gt_atTop (0:ℕ), hL.eventually_ge_atTop (8*(κ:ℝ)),
    hl.eventually_ge_atTop 1,hs] with N hN hN0 hN1 hN2
  apply polylog_count_lower_scalar hκ hN hN0 hN1
  simp only [Function.comp_apply,id_eq] at hN2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤log (log (N:ℝ))),
    abs_of_nonneg (by positivity : 0≤log (N:ℝ))] at hN2
  exact (le_inv_mul_iff₀ hκ0).mp hN2

end
end Patience.Sharp
