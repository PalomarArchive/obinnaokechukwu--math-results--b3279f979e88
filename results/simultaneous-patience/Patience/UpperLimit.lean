module
public import Patience.UpperUniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper half of the simultaneous-patience root limit -/
open Filter
open scoped Topology
namespace Patience.Upper

public theorem finite_root_le {q Z : ℝ} {n : ℕ} (hq : 1 ≤ q) (hn : 4 ≤ n)
    (hZ : 0 ≤ Z) (hz : Z ≤ 1 + ((n-1:ℕ):ℝ)*minorBound q (n-1)) :
    Z^(1/(n:ℝ))/Real.sqrt n ≤ (n:ℝ)^(2/(n:ℝ))*(q/2) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hminus : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let a := (q/2)*Real.sqrt n
  have hs : 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by nlinarith)
  have ha : 1 ≤ a := by dsimp [a]; nlinarith [mul_le_mul hq hs (by norm_num) (by linarith : 0 ≤ q)]
  have hs' : Real.sqrt n ≤ n := by apply Real.sqrt_le_iff.mpr; exact ⟨hn0.le, by nlinarith⟩
  have hb : minorBound q (n-1) ≤ (n:ℝ)*a^n := by
    unfold minorBound; rw [hminus,sub_add_cancel]
    exact mul_le_mul hs' (pow_le_pow_right₀ ha (Nat.sub_le _ _)) (by positivity) hn0.le
  have hz' : Z ≤ (n:ℝ)^2*a^n := by
    calc
      Z ≤ 1 + ((n-1:ℕ):ℝ)*((n:ℝ)*a^n) := hz.trans (by gcongr)
      _ ≤ (n:ℝ)^2*a^n := by
        rw [hminus]; nlinarith only [one_le_pow₀ ha (n := n),mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ n) (pow_nonneg (by linarith : 0 ≤ a) n)]
  have har := lt_of_lt_of_le zero_lt_one ha
  have hpow := Real.rpow_le_rpow hZ hz' (by positivity : 0 ≤ 1/(n:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast (n:ℝ) 2,
    ← Real.rpow_mul hn0.le,← Real.rpow_natCast a n,← Real.rpow_mul har.le] at hpow
  rw [show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  rw [show (2:ℝ)*(1/(n:ℝ))=2/n by ring] at hpow
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr ((by simpa only [a,mul_assoc] using hpow))

private theorem root_limsup_le {q : ℕ} (hq : 0 < q) (Z : ℕ → ℝ)
    (hZ : ∀ n, 4 ≤ n → 0 ≤ Z n ∧ Z n ≤ 1 + ((n-1:ℕ):ℝ)*minorBound q (n-1)) :
    limsup (fun n : ℕ => (Z n)^(1/(n:ℝ))/Real.sqrt n) atTop ≤ (q:ℝ)/2 := by
  let f (n : ℕ) := (Z n)^(1/(n:ℝ))/Real.sqrt n
  let g (n : ℕ) := (n:ℝ)^(2/(n:ℝ))*((q:ℝ)/2)
  have ht : Tendsto g atTop (𝓝 ((q:ℝ)/2)) := by
    have h := ((tendsto_rpow_div_mul_add 2 1 0 zero_ne_one).comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const ((q:ℝ)/2)
    simpa only [Function.comp_def,one_mul,add_zero,g] using h
  have hle : ∀ᶠ n in atTop, f n ≤ g n := (eventually_ge_atTop 4).mono (fun n hn =>
    finite_root_le (by exact_mod_cast hq) hn (hZ n hn).1 (hZ n hn).2)
  have hlo : ∀ᶠ n in atTop, 0 ≤ f n := (eventually_ge_atTop 4).mono (fun n hn =>
    div_nonneg (Real.rpow_nonneg (hZ n hn).1 _) (Real.sqrt_nonneg _))
  have habove (t : ℝ) (htq : (q:ℝ)/2 < t) : ∀ᶠ n in atTop, f n < t :=
    (hle.and (ht.eventually_lt_const htq)).mono (fun _ h => lt_of_le_of_lt h.1 h.2)
  exact (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop hlo)
    (isBoundedUnder_of_eventually_le ((habove _ (lt_add_one ((q:ℝ)/2))).mono (fun _ h => h.le)))).2 habove

/-- Unconditional upper bound on both normalized nth-root limsups. -/
public theorem simultaneous_root_limsup_le {q : ℕ} (hq : 0 < q) :
    limsup (fun n : ℕ => (U q 1 n)^(1/(n:ℝ))/Real.sqrt n) atTop ≤ (q:ℝ)/2 ∧
    limsup (fun n : ℕ => (P q 1 n n)^(1/(n:ℝ))/Real.sqrt n) atTop ≤ (q:ℝ)/2 := by
  constructor
  · apply root_limsup_le hq
    intro n hn; have : NeZero n := ⟨by omega⟩
    exact ⟨((Nat.cast_nonneg (α := ℝ) n).trans (order_le_U hq (by decide : 0 < 1) (by omega))),
      by simpa using U_le_rankBound q 0 n hq⟩
  · apply root_limsup_le hq
    intro n hn; have : NeZero n := ⟨by omega⟩
    exact ⟨((Nat.cast_nonneg (α := ℝ) n).trans (order_le_U hq (by decide : 0 < 1) (by omega))).trans
      (U_le_P hq _), by simpa using P_le_rankBound q 0 n n hq⟩

end Patience.Upper
