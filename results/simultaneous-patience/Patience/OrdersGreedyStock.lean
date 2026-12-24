module
public import Patience.OrdersGreedy
public import Patience.Orders36
public import Mathlib.Data.Nat.Log

/-! # A stock of actual available orders
Once the initial stock fits below the cap, twelve factors per level suffice
to achieve an explicit relative gap. Every exchange is between actual integer
orders realized by normalized Hadamard matrices. -/
@[expose] public section
namespace Patience.Orders
open Finset
noncomputable section

def baseFactor (j : ℕ) := 4*(3^(2*(j+1)+1)+1)
def raisedFactor (j : ℕ) := 36*(3^(2*j+1)+1)
def stock (n : ℕ) := ∏ j ∈ range n, (baseFactor j)^12
def adjusted (f : ℕ → ℕ) (n : ℕ) :=
  ∏ j ∈ range n, (baseFactor j)^(12-f j)*(raisedFactor j)^(f j)

theorem base_available (j) : Available (baseFactor j) :=
  available_mul (show Available 4 from available_pow available_two 2) (available_three_odd (j+1))

theorem raised_available (j) : Available (raisedFactor j) :=
  available_mul available_36 (available_three_odd j)

theorem adjusted_available (f : ℕ → ℕ) (n : ℕ) : Available (adjusted f n) := by
  induction n with
  | zero => simpa [adjusted] using available_one
  | succ n ih =>
    rw [adjusted,prod_range_succ]
    exact available_mul ih (available_mul (available_pow (base_available n) _) (available_pow (raised_available n) _))

theorem stock_pos (n : ℕ) : 0 < stock n := by
  unfold stock; apply prod_pos; intro i _; unfold baseFactor; positivity

theorem raised_eq_ratio (j : ℕ) : (baseFactor j : ℝ)*ratio j = (raisedFactor j : ℝ) := by
  have h (i : ℕ) : (3:ℝ)^(2*i+1)=9^i * 3 := by rw [pow_succ,pow_mul]; norm_num
  simp only [baseFactor,raisedFactor,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add_one,Nat.cast_pow,h,ratio,increment]
  rw [pow_succ]
  field_simp
  ring

theorem stock_gains (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 12) (n : ℕ) :
    (stock n : ℝ) * gains f n = (adjusted f n : ℝ) := by
  simp only [stock,gains,adjusted,Nat.cast_prod, Nat.cast_mul,Nat.cast_pow,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [←raised_eq_ratio,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (hf j)]

theorem choose_power_two {B R : ℕ} (hB : 0 < B) (h : B ≤ R) :
    ∃ p : ℕ, 2^p*B ≤ R ∧ R < 2*(2^p*B) := by
  let p := Nat.log 2 (R/B)
  have hp : R/B ≠ 0 := by exact ne_of_gt ((Nat.le_div_iff_mul_le hB).mpr (by simpa using h))
  refine ⟨p,(Nat.le_div_iff_mul_le hB).mp (Nat.pow_log_le_self 2 hp),?_⟩
  have hl := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (R/B))
  simpa [p,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hl

/-- The exact finite available-order estimate. No infinitary availability
assumption appears in the statement: the witnesses are tensor products of
explicitly constructed Paley and Walsh matrices. -/
theorem greedy_available {n R : ℕ} (h : stock (n+1) ≤ R) :
    ∃ r : ℕ, Available r ∧ r ≤ R ∧ (R:ℝ) - r < (R:ℝ) * (8/(27*9^n+1)) := by
  let B := stock (n+1)
  obtain ⟨p,hlo,hhi⟩ := choose_power_two (stock_pos (n+1)) h
  let y : ℝ := (2^p*B : ℕ)
  have hy : 0 < y := by unfold y; exact_mod_cast Nat.mul_pos (by positivity) (stock_pos _)
  have h1 : 1 ≤ (R:ℝ)/y := (le_div_iff₀ hy).mpr (by rw [one_mul]; dsimp only [y,B]; exact_mod_cast hlo)
  have h2 : (R:ℝ)/y < 2 := (div_lt_iff₀ hy).mpr (by dsimp only [y,B]; exact_mod_cast hhi)
  obtain ⟨f,hf,hlo',hhi'⟩ := greedy_expansion ((R:ℝ)/y) h1 h2 n
  let r := 2^p * adjusted f (n+1)
  have hval : y*gains f (n+1) = (r:ℝ) := by
    dsimp only [y,r,B]
    push_cast
    rw [mul_assoc,stock_gains f (fun j => (hf j).le)]
  have hrlo := (le_div_iff₀ hy).mp hlo'
  rw [mul_comm,hval] at hrlo
  have hrhi := (div_lt_iff₀ hy).mp hhi'
  rw [mul_comm,←mul_assoc y,hval] at hrhi
  have hnon : 0 ≤ increment n := by unfold increment; positivity
  refine ⟨r,available_mul (available_pow available_two p) (adjusted_available f _),by exact_mod_cast hrlo,?_⟩
  change (R:ℝ) - r < (R:ℝ) * increment n
  unfold ratio at hrhi
  nlinarith only [hrhi, mul_nonneg (sub_nonneg.mpr hrlo) hnon]

end
end Patience.Orders
