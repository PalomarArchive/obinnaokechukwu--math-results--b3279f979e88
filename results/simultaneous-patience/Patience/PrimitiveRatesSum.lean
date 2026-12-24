module
public import Patience.PrimitiveRatesParameters
public import Mathlib.Algebra.BigOperators.Intervals
/-! # Numerical slack after summing over distinct small primes and binary codimensions -/
@[expose] public section
namespace Patience.Primitive.Rates
open Finset
noncomputable section

private theorem inv_square_range (N : ℕ) :
    (∑ k ∈ range N,1/((k:ℝ)+2)^2) ≤ 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have step : (1:ℝ)/((n:ℝ)+2)^2 ≤ 1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
      have h1 : 0<(n:ℝ)+1 := by positivity
      have h2 : 0<(n:ℝ)+2 := by positivity
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    linarith

private theorem inv_square_sum (P : Finset ℕ) (hp : ∀ p∈P, 2≤p) :
    (∑ p∈P,(1:ℝ)/(p:ℝ)^2) ≤ 1 := by
  let hi := P.sup id+1
  have hs : P ⊆ Ico 2 hi := fun p hm => mem_Ico.mpr ⟨hp p hm,
    Nat.lt_succ_of_le (le_sup (f:=id) hm)⟩
  calc _ ≤ ∑ p∈Ico 2 hi,(1:ℝ)/(p:ℝ)^2 := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
       _ = ∑ p∈range (hi-2),(1:ℝ)/((p:ℝ)+2)^2 := by
         rw [sum_Ico_eq_sum_range]; simp [Nat.cast_add,add_comm]
       _ ≤ _ := (inv_square_range _).trans (sub_le_self _ (by positivity))

private theorem geom_range (r : ℝ) (hr : 0≤r) (hr' : r≤3/4) (N : ℕ) :
    (∑ i∈range N,r^i) ≤ 4 := by
  have z : ∀ m : ℕ,(∑ i∈range m,(3/4:ℝ)^i)=4*(1-(3/4:ℝ)^m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,pow_succ,ih]; ring
  refine (sum_le_sum (fun i _ => pow_le_pow_left₀ hr hr' i)).trans ?_
  rw [z]; linarith [pow_nonneg (by norm_num : 0≤(3/4:ℝ)) N]

private theorem sum_codim (D : Finset ℕ) (hd : ∀ d∈D,65≤d)
    (r : ℝ) (hr : 0≤r) (hu : r≤3/4) :
    (∑ d∈D,r^d) ≤ 4*r^2*(3/4:ℝ)^63 := by
  let hi := D.sup id+1
  have hs : D ⊆ Ico 65 hi := fun d hm => mem_Ico.mpr ⟨hd d hm,Nat.lt_succ_of_le (le_sup (f:=id) hm)⟩
  calc
    _ ≤ ∑ d∈Ico 65 hi,r^d := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = r^65*(∑ d∈range (hi-65),r^d) := by
      rw [sum_Ico_eq_sum_range,mul_sum]; exact sum_congr rfl (fun _ _ => by rw [pow_add])
    _ ≤ r^65*4 := mul_le_mul_of_nonneg_left (geom_range r hr hu _) (pow_nonneg hr _)
    _ = 4*r^2*r^63 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 63) (by positivity)

/-- The paper sums over primes, but even allowing *all* distinct integers p≥2
and arbitrary distinct codimensions d≥65 gives less than 0.001. No asymptotic
or primality assumption is needed for this numerical slack. -/
theorem small_prime_sum (P D : Finset ℕ) (hp : ∀ p∈P,2≤p) (hd : ∀ d∈D,65≤d) :
    (∑ p∈P,∑ d∈D,((11/10:ℝ)/p)^d) < 1/1000 := by
  let c := 8*(3/4:ℝ)^63
  have point (p : ℕ) (hm : p∈P) : (∑ d∈D,((11/10:ℝ)/p)^d) ≤ c*(1/(p:ℝ)^2) := by
    have hpr : (2:ℝ)≤p := by exact_mod_cast hp p hm
    have hpos : (0:ℝ)<p := by linarith
    have H := sum_codim D hd ((11/10:ℝ)/p) (by positivity) ((div_le_iff₀ hpos).mpr (by linarith))
    refine H.trans ?_
    dsimp [c]
    field_simp
    norm_num
  refine (sum_le_sum point).trans_lt ?_
  rw [←mul_sum]
  calc c*(∑ p∈P,1/(p:ℝ)^2) ≤ c*1 := mul_le_mul_of_nonneg_left (inv_square_sum P hp) (by dsimp [c]; positivity)
       _ < _ := by norm_num [c]

end
end Patience.Primitive.Rates
end
