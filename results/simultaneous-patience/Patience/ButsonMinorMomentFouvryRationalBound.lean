module
public import Patience.ButsonMinorMomentFouvryLog

/-! Fouvry–Tenenbaum's rational friable wave estimate, with the exact
power scales exposed before the perturbation step. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The three source power scales after distributing the leading X
over the square-root ratios. -/
def fouvryPowerScale (X y q : ℝ) : ℝ :=
  Real.sqrt y * Real.sqrt X * Real.sqrt (Real.sqrt X) +
    X / Real.sqrt q + Real.sqrt (q*y) * Real.sqrt X

private theorem fouvry_sqrt_add_le (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    Real.sqrt (a+b+c) ≤ Real.sqrt a+Real.sqrt b+Real.sqrt c := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,
    Real.sqrt_nonneg a,Real.sqrt_nonneg b,Real.sqrt_nonneg c,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

private theorem fouvry_scale_root_le {X y q : ℝ} (hX : 0<X) (hy : 0≤y) (hq : 0<q) :
    X * Real.sqrt (1/q+3*y/Real.sqrt X+q*y/X) ≤ 2*fouvryPowerScale X y q := by
  let T := Real.sqrt X
  have hT : 0<T := Real.sqrt_pos.mpr hX
  have hTX : T*T=X := by simpa [T,pow_two] using Real.sq_sqrt hX.le
  have hs := fouvry_sqrt_add_le (1/q) (3*y/T) (q*y/X) (by positivity) (by positivity) (by positivity)
  have h1 : X*Real.sqrt (1/q) = X/Real.sqrt q := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
    ring
  have h2 : X*Real.sqrt (3*y/T) ≤ 2*(Real.sqrt y*T*Real.sqrt T) := by
    have hle : 3*y/T≤4*y/T := div_le_div_of_nonneg_right (by linarith) hT.le
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hX.le).trans_eq ?_
    have h4 : Real.sqrt (4:ℝ)=2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [Real.sqrt_div (by positivity : 0≤4*y),Real.sqrt_mul (by norm_num : (0:ℝ)≤4), h4]
    have hsT := Real.sq_sqrt hT.le
    have hs0 := Real.sqrt_pos.mpr hT
    have hh : X/Real.sqrt T=T*Real.sqrt T := by
      apply (div_eq_iff hs0.ne').2
      rw [mul_assoc,←pow_two,hsT,hTX]
    rw [show X*(2*Real.sqrt y/Real.sqrt T)=2*Real.sqrt y*(X/Real.sqrt T) by ring,hh]
    ring
  have h3 : X*Real.sqrt (q*y/X) = Real.sqrt (q*y)*T := by
    rw [Real.sqrt_div (mul_nonneg hq.le hy)]
    change X*(Real.sqrt (q*y)/T)=Real.sqrt (q*y)*T
    field_simp
    nlinarith [congrArg (fun z => Real.sqrt (q*y)*z) hTX]
  calc
    _ ≤ X*(Real.sqrt (1/q)+Real.sqrt (3*y/T)+Real.sqrt (q*y/X)) :=
      mul_le_mul_of_nonneg_left hs hX.le
    _ = X*Real.sqrt (1/q)+X*Real.sqrt (3*y/T)+X*Real.sqrt (q*y/X) := by ring
    _ ≤ _ := by
      rw [h1,h3]
      unfold fouvryPowerScale
      change _ ≤ 2*(Real.sqrt y*T*Real.sqrt T+X/Real.sqrt q+Real.sqrt (q*y)*T)
      linarith [div_nonneg hX.le (Real.sqrt_nonneg q),mul_nonneg (Real.sqrt_nonneg (q*y)) hT.le]

private theorem fouvryPowerScale_nonneg {X y q : ℝ} (hX : 0≤X) :
    0≤fouvryPowerScale X y q := by unfold fouvryPowerScale; positivity

/-- Actual rational wave bound with the genuine source logarithm
power (using 1+log to keep the harmless low-scale normalization). -/
theorem fouvryRationalWave_bound {X q a : ℕ} (hX : 0<X) (hq : 0<q)
    (ha : a.Coprime q) {y : ℝ} (hy : 1≤y) (hyX : y≤Real.sqrt X) :
    ‖smoothCircleWave X y ((a:ℝ)/q)‖ ≤
      50*(1+Real.log ((q:ℝ)*X))^3*fouvryPowerScale X y q := by
  classical
  let T := Real.sqrt (X:ℝ)
  let L := 1+Real.log ((q:ℝ)*X)
  let S := fouvryPowerScale X y q
  let f (n : ℕ) := smoothCircleChar ((n:ℝ)*((a:ℝ)/q))
  have hT : 1≤T := hy.trans hyX
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hTX : T*T=X := by simp [T, hX0.le]
  have hL : 1≤L := by
    dsimp [L]
    have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hq : (1:ℝ)≤q) (by exact_mod_cast hX : (1:ℝ)≤X))
    linarith
  have hTscale : T≤S := by
    have hY : 1≤Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
    have hTr : 1≤Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
    have he : T≤Real.sqrt y*T*Real.sqrt T := by
      have hh := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hY hTr) (by linarith : 0≤T)
      nlinarith
    dsimp [S,fouvryPowerScale]
    linarith [div_nonneg hX0.le (Real.sqrt_nonneg (q:ℝ)),mul_nonneg (Real.sqrt_nonneg ((q:ℝ)*y))
      (Real.sqrt_nonneg X)]
  have hsmall :
      ‖∑ n∈(friables X y).filter (fun n : ℕ => ¬T<(n:ℝ)), f n‖≤T := by
    let U := (friables X y).filter (fun n : ℕ => ¬T<(n:ℝ))
    have hsub : U ⊆ Icc 1 ⌊T⌋₊ := fun n hn =>
      mem_Icc.mpr ⟨(mem_friables_iff.mp (mem_filter.mp hn).1).2.1,
        Nat.le_floor (le_of_not_gt (mem_filter.mp hn).2)⟩
    change ‖∑ n∈U, f n‖≤_
    refine (norm_sum_le _ _).trans ?_
    have hnorm (n : ℕ) : ‖f n‖=1 := by simp [f,smoothCircleChar,Complex.norm_exp,Complex.mul_re]
    simp only [hnorm,sum_const,nsmul_eq_mul,mul_one]
    have hc : U.card≤⌊T⌋₊ := by simpa using card_le_card hsub
    exact (by exact_mod_cast hc : (U.card:ℝ)≤⌊T⌋₊).trans (Nat.floor_le (by linarith))
  have hupper :
      ‖∑ n∈(friables X y).filter (fun n : ℕ => T<(n:ℝ)), f n‖ ≤ 48*L^3*S := by
    have h := fouvryUpperRational_bound hq ha hT hTX (by linarith : 0≤y) hyX
    let P := ∑ p∈fouvryPrimeIndices X y, if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)
    let B := Real.sqrt (1/(q:ℝ)+3*y/T+(q:ℝ)*y/X)
    have h' : ‖∑ n∈(friables X y).filter (fun n : ℕ => T<(n:ℝ)), f n‖ ≤
        fouvrySumFactor X T*(2*(X:ℝ))*P*B := by
      simpa only [P,B,f,mul_div_assoc] using h
    refine h'.trans ?_
    have hF := fouvryFiniteFactor_log_le hX hq hT hTX (y:=y)
    have hB := fouvry_scale_root_le hX0 (by linarith : 0≤y) hq0
    have hL3 : 0≤L^3 := by positivity
    calc
      _ = (fouvrySumFactor X T*P)*(2*((X:ℝ)*B)) := by ring
      _ ≤ 12*L^3*(2*((X:ℝ)*B)) :=
        mul_le_mul_of_nonneg_right hF (by positivity)
      _ ≤ 12*L^3*(2*(2*S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
      _ = _ := by ring
  change ‖∑ n∈friables X y, f n‖≤50*L^3*S
  rw [←Finset.sum_filter_add_sum_filter_not (s:=friables X y) (p:=fun n : ℕ => T<(n:ℝ))]
  refine (norm_add_le _ _).trans ((add_le_add hupper hsmall).trans ?_)
  have hL3 : 1≤L^3 := one_le_pow₀ hL
  have hS : 0≤S := fouvryPowerScale_nonneg hX0.le
  nlinarith [mul_le_mul_of_nonneg_right hL3 hS]

end
end Patience.Sharp
