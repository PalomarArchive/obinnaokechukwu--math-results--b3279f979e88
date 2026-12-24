module
public import Patience.OrdersGreedyStock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # All sufficiently large caps have a close available order
We use the paper's last level, the integer base-nine logarithm of the
power of the binary length. The crude but explicit cutoff makes the proof
independent of any unquantified density of Hadamard orders. -/
@[expose] public section
namespace Patience.Orders
open Finset Filter
noncomputable section

theorem base_factor_le (j : ℕ) : baseFactor j ≤ 2^(8*(j+1)) := by
  have he : baseFactor j = 108*9^j+4 := by
    unfold baseFactor
    rw [pow_succ,pow_mul]
    norm_num
    ring
  rw [he]
  calc
    108*9^j+4 ≤ 112*9^j := by
      have hp : 0 < 9^j := by positivity
      omega
    _ ≤ 256*256^j := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(8*(j+1)) := by rw [pow_mul,pow_succ]; norm_num; omega

theorem stock_le_power (n : ℕ) : stock n ≤ 2^(96*n^2) := by
  induction n with
  | zero => simp [stock]
  | succ n ih =>
    rw [stock,prod_range_succ]
    calc
      _ ≤ 2^(96*n^2) * (2^(8*(n+1)))^12 := Nat.mul_le_mul ih (Nat.pow_le_pow_left (base_factor_le n) _)
      _ = 2^(96*n^2+8*(n+1)*12) := by rw [pow_add,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- Cubes are eventually smaller than integral powers of two, with an
elementary onset suitable for the double-logarithmic stock bound. -/
theorem cube_le_two_pow (u : ℕ) : (u+10)^3 ≤ 2^(u+10) := by
  induction u with
  | zero => decide
  | succ u ih =>
    calc
      ((u+1)+10)^3 ≤ (u+10)^3*2 := by
        ring_nf
        omega
      _ ≤ 2^(u+10)*2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [←pow_succ]

def lastLevel (A R : ℕ) := Nat.log 9 ((Nat.log 2 R+1)^(A+1))

def fitThreshold (A : ℕ) := 2^(2^(384*(A+1)^2+11))

theorem stock_fits (A R : ℕ) (hR : fitThreshold A ≤ R) :
    stock (lastLevel A R+1) ≤ R := by
  let m := A+1
  let L := Nat.log 2 R
  let u := Nat.log 2 (L+1)
  let n := lastLevel A R
  have hm : 0 < m := by dsimp [m]; omega
  have hL : 2^(384*m^2+11) ≤ L := Nat.le_log_of_pow_le (by decide) hR
  have hu : 384*m^2+11 ≤ u := Nat.le_log_of_pow_le (by decide) (Nat.le_succ_of_le hL)
  have hu1 : 1 ≤ u := by omega
  have hbound : (L+1)^m < 9^((u+1)*m) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+1))
      (Nat.pow_le_pow_left (by decide) _)) (by omega)
  have hn : n < (u+1)*m := Nat.log_lt_of_lt_pow (by positivity) hbound
  have hs : n+1 ≤ (2*u)*m := (Nat.succ_le_of_lt hn).trans (Nat.mul_le_mul_right _ (by omega))
  have hc : u^3 ≤ 2^u := by
    have he : u-10+10=u := by omega
    simpa only [he] using cube_le_two_pow (u-10)
  have hsq : 96*(n+1)^2 ≤ (384*m^2)*u^2 := by
    calc _ ≤ 96*((2*u)*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
         _ = _ := by ring
  have hu' : (384*m^2)*u^2 < u*u^2 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hstock : 96*(n+1)^2 ≤ L := by
    have hp : 2^u ≤ L+1 := Nat.pow_log_le_self 2 (by omega)
    have he : u*u^2=u^3 := by ring
    omega
  exact (stock_le_power _).trans ((Nat.pow_le_pow_right (by decide) hstock).trans
    (Nat.pow_log_le_self 2 (by have hp : 0 < fitThreshold A := by unfold fitThreshold; positivity
                               omega)))

theorem real_log_le_length {R : ℕ} (hR : 0 < R) :
    Real.log R ≤ ((Nat.log 2 R + 1 : ℕ) : ℝ) := by
  have he : (R:ℝ) < (2:ℝ)^(Nat.log 2 R+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  have hl := Real.log_le_log (Nat.cast_pos.mpr hR) he.le
  rw [Real.log_pow] at hl
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact hl.trans (by have hpos : 0 ≤ ((Nat.log 2 R+1 : ℕ):ℝ) := by positivity
                     nlinarith)

theorem available_at_threshold (A R : ℕ) (hR : fitThreshold A ≤ R) :
    ∃ r : ℕ, Available r ∧ r ≤ R ∧ (R:ℝ)-r ≤ 3*R/(Real.log R)^(A+1) := by
  have hlarge : 1 < R := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by decide) : 1 < fitThreshold A) hR
  have hpos : 0 < R := by omega
  let L := Nat.log 2 R
  let n := lastLevel A R
  obtain ⟨r,hr,hrR,hgap⟩ := greedy_available (stock_fits A R hR)
  have hcut : ((L+1:ℕ):ℝ)^(A+1) < (9:ℝ)^n*9 := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 9) ((L+1)^(A+1))
    rw [pow_succ] at hh
    exact_mod_cast hh
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast hlarge)
  have hpow : (Real.log R)^(A+1) ≤ ((L+1:ℕ):ℝ)^(A+1) :=
    pow_le_pow_left₀ hlog.le (real_log_le_length hpos) _
  have hscale : 8/(27*(9:ℝ)^n+1) ≤ 3/(Real.log R)^(A+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hcut,hpow,pow_pos (by norm_num : (0:ℝ)<9) n]
  refine ⟨r,hr,hrR,hgap.le.trans ?_⟩
  calc _ ≤ (R:ℝ)*(3/(Real.log R)^(A+1)) := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
       _ = _ := by ring

/-- Lemma on available orders, existence part, in every power of the logarithm.
The growing input thresholds in A are permitted; the multiplicative constant
can in fact be fixed to three. -/
theorem eventually_available (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∃ r : ℕ, Available r ∧ r ≤ R ∧ (R:ℝ)-r ≤ C*R/(Real.log R)^(A+1) :=
  ⟨3, by norm_num, eventually_atTop.mpr ⟨fitThreshold A,available_at_threshold A⟩⟩

end
end Patience.Orders
