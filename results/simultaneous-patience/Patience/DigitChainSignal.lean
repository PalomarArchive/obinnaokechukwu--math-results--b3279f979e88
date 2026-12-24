module
public import Patience.DigitChainNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Forward propagation of a delayed signal
The proof allows digits at every level after the delay. This costs a factor
two, still within the 1/64 error budget at the paper's parameters. -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

/-- Recurrence of one input column on an indefinitely extended register. -/
def act (f : ℕ → Lane → ℤ) : ℕ → Lane → ℤ
  | 0,u => f 0 u
  | k+1,u => f (k+1) u - ∑ t : Fin 2, act f k (u.1,t)

theorem act_add (f g : ℕ → Lane → ℤ) (k : ℕ) (u : Lane) :
    act (fun j t => f j t + g j t) k u = act f k u + act g k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp only [act,ih,Finset.sum_add_distrib]; ring

theorem act_spike (z : ℤ) (k : ℕ) (u : Lane) :
    act (fun j _ => if j=0 then z else 0) k u = (-2:ℤ)^k*z := by
  induction k generalizing u with
  | zero => simp [act]
  | succ k ih => simp [act,ih,pow_succ]; ring

/-- The actual matrix R, not an unconstrained recurrence. -/
theorem act_row {n : ℕ} (f : ℕ → Lane → ℤ) (k : ℕ) (hk : k<n) (u : Lane) :
    ∑ j : Idx n, row k u j*f j.1.val j.2 = act f k u := by
  have hi (t : ℕ) (ht : t<n) (v : Lane) :
      ∑ j : Idx n, impulse t v j*f j.1.val j.2 = f t v := by
    let i : Idx n := (⟨t,ht⟩,v)
    have hI (j : Idx n) : impulse t v j = if i=j then 1 else 0 := by
      simp [impulse,i,Prod.ext_iff,Fin.ext_iff]
    simp [hI,ite_mul,i]
  induction k generalizing u with
  | zero => exact hi 0 hk u
  | succ k ih =>
    simp only [row,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,hi _ hk]
    rw [Finset.sum_comm]; simp [ih (by omega : k<n),act]

theorem act_delayed_zero (f : ℕ → Lane → ℤ) (D : ℕ) (hd : ∀ k<D, ∀ u, f k u=0)
    {k : ℕ} (hk : k<D) (u : Lane) : act f k u=0 := by
  induction k generalizing u with
  | zero => exact hd _ hk _
  | succ k ih => simp [act,hd _ hk,ih (by omega : k<D)]

theorem act_delayed_bound (f : ℕ → Lane → ℤ) (D : ℕ) (hd : ∀ k<D, ∀ u, f k u=0)
    (hb : ∀ k u, |f k u|≤1) (a : ℕ) (u : Lane) :
    |act f (D+a) u| ≤ (2:ℤ)^(a+1)-1 := by
  induction a generalizing u with
  | zero =>
    cases D with
    | zero => simpa [act] using hb 0 u
    | succ D =>
      simp [act, act_delayed_zero f (D+1) hd (Nat.lt_succ_self D),hb]
  | succ a ih =>
    change |f (D+a+1) u - ∑ t : Fin 2, act f (D+a) (u.1,t)| ≤ _
    refine (abs_sub _ _).trans ?_
    have hsum := Finset.abs_sum_le_sum_abs (fun t : Fin 2 => act f (D+a) (u.1,t)) Finset.univ
    simp only [Fin.sum_univ_two] at hsum ⊢
    rw [pow_succ (2:ℤ) (a+1)]
    linarith [hb (D+a+1) u, ih (u.1,0), ih (u.1,1)]

/-- Source constant, with delay expressed by 2^D ≥ 128 times the number of columns. -/
theorem scaled_delayed_bound (f : ℕ → Lane → ℤ) (D : ℕ) (hd : ∀ k<D, ∀ u, f k u=0)
    (hb : ∀ k u, |f k u|≤1) (m : ℕ) (hm : 128*m ≤ 2^D) (k : ℕ) (u : Lane) :
    64*(m:ℤ)*|act f k u| ≤ (2:ℤ)^k := by
  by_cases h : k<D
  · rw [act_delayed_zero f D hd h]; simp
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have he := act_delayed_bound f D hd hb a u
    have hm' : (128:ℤ)*m ≤ (2:ℤ)^D := by exact_mod_cast hm
    have hp : 0 ≤ (2:ℤ)^a := by positivity
    have h1 := mul_le_mul_of_nonneg_right hm' hp
    have h2 := mul_le_mul_of_nonneg_left he (by positivity : (0:ℤ) ≤ 64*m)
    rw [pow_add]
    rw [pow_succ] at h2
    nlinarith
end Patience.DigitChain
