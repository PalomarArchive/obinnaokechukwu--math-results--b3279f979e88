module
public import Patience.OrdersGreedyDensity
public import Mathlib.Data.Nat.Find

/-! # Executable integer order selection
A pass tests at most thirteen token counts per level, comparing integer
products. It records a chosen factorization by the number of raised factors
at each level. No real logarithm or chosen existence witness is evaluated. -/
@[expose] public section
namespace Patience.Orders
open Finset

def reserve (j n : ℕ) : ℕ := ∏ i ∈ range n, baseFactor (j+i)^12
def exchange (j m : ℕ) := baseFactor j ^ (12-m) * raisedFactor j ^ m
def pick (R c j z : ℕ) := Nat.findGreatest (fun m => c*exchange j m*z ≤ R) 12

def pass (R : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,c => c
  | n+1,j,c =>
    let m := pick R c j (reserve (j+1) n)
    pass R n (j+1) (c*exchange j m)

def chosen (R n : ℕ) :=
  let B := stock (n+1)
  pass R (n+1) 0 (2^(Nat.log 2 (R/B)))

theorem reserve_zero (n) : reserve 0 n = stock n := by simp [reserve,stock]
theorem reserve_succ (j n) : reserve j (n+1) = baseFactor j ^12 * reserve (j+1) n := by
  simp [reserve,prod_range_succ',Nat.add_comm,Nat.add_left_comm,mul_comm]
theorem exchange_zero (j) : exchange j 0 = baseFactor j^12 := by simp [exchange]
theorem exchange_real (j m) (hm : m≤12) : (exchange j m:ℝ) = (baseFactor j:ℝ)^12 * ratio j^m := by
  simp only [exchange,Nat.cast_mul,Nat.cast_pow]
  rw [←raised_eq_ratio,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hm]
theorem exchange_available (j m) : Available (exchange j m) :=
  available_mul (available_pow (base_available _) _) (available_pow (raised_available _) _)

theorem pick_bounds {R c j z : ℕ} (hlo : c*baseFactor j^12*z≤R)
    (hhi : (R:ℝ) < (c*baseFactor j^12*z : ℕ)*ratio j^12) :
    let t := pick R c j z
    c*exchange j t*z ≤ R ∧ (R:ℝ)< (c*exchange j t*z : ℕ)*ratio j := by
  intro t
  have h0 : c*exchange j 0*z ≤R := by rwa [exchange_zero]
  have ht : t≤12 := Nat.findGreatest_le _
  have hfit : c*exchange j t*z≤R := Nat.findGreatest_spec (P:=fun m => c*exchange j m*z≤R) (Nat.zero_le 12) h0
  have hcst (i : ℕ) (hi : i≤12) :
      (c*exchange j i*z : ℕ) = ((c*baseFactor j^12*z:ℕ):ℝ) * ratio j^i := by
    push_cast
    rw [exchange_real j i hi]
    ring
  have ht' : t < 12 := by
    by_contra! hn
    have he : t=12 := by omega
    have hh : ((c*exchange j t*z:ℕ):ℝ) ≤ R := by exact_mod_cast hfit
    rw [hcst t ht,he] at hh
    exact hhi.not_ge hh
  have hn : ¬c*exchange j (t+1)*z≤R :=
    Nat.findGreatest_is_greatest (P:=fun m => c*exchange j m*z≤R)
      (by change t<t+1; omega) (by omega)
  have hnext : (R:ℝ) < (c*exchange j (t+1)*z:ℕ) := by exact_mod_cast (lt_of_not_ge hn)
  rw [hcst (t+1) (by omega),pow_succ (ratio j) t,←mul_assoc,←hcst t ht] at hnext
  exact ⟨hfit,hnext⟩

theorem pass_correct (R j c n : ℕ) (ha : Available c) (hlo : c*reserve j (n+1) ≤ R)
    (hhi : (R:ℝ) < (c*reserve j (n+1):ℕ) * ratio j^12) :
    let r := pass R (n+1) j c
    Available r ∧ r ≤ R ∧ (R:ℝ)<r*ratio (j+n) := by
  rw [reserve_succ,←mul_assoc] at hlo hhi
  let t := pick R c j (reserve (j+1) n)
  let y := c*exchange j t
  have hp := pick_bounds hlo hhi
  have hy : Available y := available_mul ha (exchange_available j t)
  cases n with
  | zero =>
    have he : reserve (j+1) 0 = 1 := by simp [reserve]
    simpa only [pass,←show c*exchange j (pick R c j (reserve (j+1) 0))=y from rfl,
      he,mul_one,Nat.add_zero] using (show Available y ∧ y*reserve (j+1) 0≤R ∧
        (R:ℝ) < (y*reserve (j+1) 0:ℕ)*ratio j from ⟨hy,hp.1,hp.2⟩)
  | succ n =>
    have hcap : (R:ℝ) < (y*reserve (j+1) (n+1):ℕ)*ratio (j+1)^12 :=
      hp.2.trans_le (mul_le_mul_of_nonneg_left (ratio_shrinks j) (Nat.cast_nonneg _))
    have ih := pass_correct R (j+1) y n hy hp.1 hcap
    change Available (pass R (n+1) (j+1) y) ∧ pass R (n+1) (j+1) y ≤ R ∧ (R:ℝ) < (pass R (n+1) (j+1) y:ℝ)*ratio (j+(n+1))
    exact ⟨ih.1,ih.2.1,by simpa only [show j+1+n=j+(n+1) by omega] using ih.2.2⟩
termination_by n

theorem chosen_available {n R : ℕ} (h : stock (n+1)≤R) :
    Available (chosen R n) ∧ chosen R n≤R ∧ (R:ℝ)<(chosen R n:ℝ)*ratio n := by
  let B := stock (n+1)
  let p := Nat.log 2 (R/B)
  have hB : 0 < B := stock_pos _
  have hp : R/B ≠ 0 := ne_of_gt ((Nat.le_div_iff_mul_le hB).mpr (by simpa [B] using h))
  have hlo : 2^p*B ≤ R := (Nat.le_div_iff_mul_le hB).mp (Nat.pow_log_le_self 2 hp)
  have hh := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (R/B))
  have hh' : R < (2^p*B)*2 := by simpa [p,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  have hhi : (R:ℝ) < (2^p*B:ℕ)*ratio 0^12 :=
    (show (R:ℝ) < (2^p*B:ℕ)*2 by exact_mod_cast hh').trans_le
      (mul_le_mul_of_nonneg_left ratio_zero (Nat.cast_nonneg _))
  rw [show B=reserve 0 (n+1) from (reserve_zero _).symm] at hlo hhi
  change Available (pass R (n+1) 0 (2^p)) ∧ pass R (n+1) 0 (2^p)≤R ∧ (R:ℝ)<(pass R (n+1) 0 (2^p):ℝ)*ratio n
  simpa only [Nat.zero_add] using pass_correct R 0 (2^p) n (available_pow available_two _) hlo hhi

end Patience.Orders
