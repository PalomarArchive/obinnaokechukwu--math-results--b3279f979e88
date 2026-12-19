module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Finite binomial loss in log coordinates
Avoid fractions in the mode argument by using integer masses with
common denominator n^n. Thus k=0, k=n and even n=0 require no 0/0.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Config

def modeTerm (n k i : ℕ) := n.choose i * k^i * (n-k)^(n-i)
def bit (n : ℕ) := Real.logb 2 n
def H (n k : ℕ) := (n:ℝ)*bit n - (k:ℝ)*bit k - ((n-k:ℕ):ℝ)*bit (n-k)

private lemma adjacent {n k i : ℕ} (hi : i < n) :
    ((i+1)*(n-k)) * modeTerm n k (i+1) = ((n-i)*k) * modeTerm n k i := by
  unfold modeTerm
  rw [show n-i = n-(i+1)+1 by omega, pow_succ (n-k), pow_succ k]
  calc
    _ = (n.choose (i+1) * (i+1)) * k^(i) * k * (n-k)^(n-(i+1)) * (n-k) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq, show n-i = n-(i+1)+1 by omega]; ac_rfl

private lemma mode_up {n k i : ℕ} (hi : i < k) (hk : k ≤ n) :
    modeTerm n k i ≤ modeTerm n k (i+1) := by
  have ht : 0 < (n-i)*k := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [← adjacent (by omega)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul hi (Nat.sub_le_sub_left hi.le _)).trans_eq
    (Nat.mul_comm _ _))

private lemma mode_down {n k i : ℕ} (hi : k ≤ i) (hn : i < n) :
    modeTerm n k (i+1) ≤ modeTerm n k i := by
  have ht : 0 < (i+1)*(n-k) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [adjacent hn]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.sub_le_sub_left hi _) (Nat.le_succ_of_le hi)).trans_eq
    (Nat.mul_comm _ _))

theorem mode {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) :
    modeTerm n k i ≤ modeTerm n k k := by
  rcases le_total i k with he|he
  · exact Nat.decreasingInduction (motive:=fun j _ => modeTerm n k j ≤ modeTerm n k k)
      (fun _ hj ih => (mode_up hj hk).trans ih) le_rfl he
  · induction i,he using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (mode_down hj hi).trans (ih (by omega))

private lemma mode_bounds {n k : ℕ} (hk : k ≤ n) :
    modeTerm n k k ≤ n^n ∧ n^n ≤ (n+1) * modeTerm n k k := by
  have he : (∑ i ∈ range (n+1), modeTerm n k i) = n^n := by
    calc
      _ = (k + (n-k))^n := by
        rw [add_pow]
        exact sum_congr rfl fun i _ => by unfold modeTerm; ac_rfl
      _ = _ := by rw [Nat.add_sub_of_le hk]
  rw [← he]
  refine ⟨single_le_sum (f:=modeTerm n k) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
  simpa using sum_le_card_nsmul (range (n+1)) (modeTerm n k) (modeTerm n k k)
    (fun i hi => mode hk (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma bit_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : bit m ≤ bit n := by
  exact (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr hm)
    (Nat.cast_pos.mpr (hm.trans_le h))).mpr (Nat.cast_le.mpr h)

lemma bit_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : bit (m*n) = bit m + bit n := by
  rw [bit, Nat.cast_mul, Real.logb_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hn).ne']
  rfl

lemma bit_pow (m n : ℕ) : bit (m^n) = (n:ℝ)*bit m := by
  rw [bit, Nat.cast_pow, Real.logb_pow]
  rfl

private lemma self_pos (n : ℕ) : 0 < n^n := by
  cases n with
  | zero => simp
  | succ n => exact Nat.pow_pos (Nat.succ_pos _)

theorem choose_entropy {n k : ℕ} (hk : k ≤ n) :
    H n k - bit (n+1) ≤ bit (n.choose k) ∧ bit (n.choose k) ≤ H n k := by
  obtain ⟨hl,hu⟩ := mode_bounds hk
  have hc := Nat.choose_pos hk
  have hp : 0 < modeTerm n k k := Nat.mul_pos (Nat.mul_pos hc (self_pos k)) (self_pos _)
  have hl' := bit_mono hp hl
  have hu' := bit_mono (self_pos _) hu
  rw [bit_mul (Nat.succ_pos _) hp] at hu'
  unfold modeTerm at hl' hu'
  rw [bit_mul (Nat.mul_pos hc (self_pos k)) (self_pos _), bit_mul hc (self_pos k),
    bit_pow,bit_pow,bit_pow] at hl' hu'
  unfold H
  constructor <;> linarith

end AdderBounds.Graph.Config
