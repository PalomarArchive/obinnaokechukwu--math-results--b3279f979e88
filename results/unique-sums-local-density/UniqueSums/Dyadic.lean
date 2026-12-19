module

public import UniqueSums.Counts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Definitions for the dyadic budget criterion (Theorem 2).
Demands are extended by zero at inadmissible positive depths; all floors are real-to-natural
floors of nonnegative numbers. Uniform boundedness of nonnegative partial sums avoids treating
a divergent real tsum as zero. -/

namespace UniqueSums

open scoped BigOperators Classical

/-- Membership is built into the domain of the ordinary-sum map. -/
def UniqueSumsFamily {r : ℕ} (A : Fin r → Set ℕ) : Prop :=
  Function.Injective (fun x : (i : Fin r) → A i => ∑ i, (x i).val)

/-- Number of integer points of A in [x,y), including the left endpoint but not the right. -/
noncomputable def halfOpenCount (A : Set ℕ) (x y : ℝ) : ℝ :=
  ((Finset.range (⌊y⌋₊+1)).filter (fun z => z ∈ A ∧ x ≤ (z:ℝ) ∧ (z:ℝ) < y)).card

def Regular {r : ℕ} (A : Fin r → Set ℕ) (α : Fin r → ℝ) : Prop :=
  ∀ i, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
  c*x^(α i) ≤ halfOpenCount (A i) x (2*x) ∧ halfOpenCount (A i) x (2*x) ≤ C*x^(α i)

/-- Natural dyadic cell as a set of integers; index bounds are specified separately. -/
noncomputable def dyadicCell (A : Set ℕ) (n k j : ℕ) : Finset ℕ :=
  (Finset.Ico (j*2^(n-k)) ((j+1)*2^(n-k))).filter (· ∈ A)

structure DemandArray (r : ℕ) (α : Fin r → ℝ) where
  demand : Fin r → ℕ → ℕ → ℝ
  nonneg : ∀ i n k, 0 ≤ demand i n k
  beyond : ∀ i (n k : ℕ), ⌊α i*n⌋₊ < k → demand i n k = 0
  mono : ∀ i n k l, 1 ≤ k → k ≤ l → demand i n l ≤ demand i n k

/-- Bounded nonnegative sum on every diagonal k=n−h, with one bound per coordinate. -/
def BoundedBudget {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) : Prop :=
  ∀ i, ∃ D : ℝ, ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N, u.demand i n (n-h) ≤ D

def Realizes {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (A : Fin r → Set ℕ) : Prop :=
  (∀ i a, a ∈ A i → 0 < a) ∧ Regular A α ∧ UniqueSumsFamily A ∧
  ∃ c > (0:ℝ), ∀ i (n k j : ℕ), 1 ≤ n → 1 ≤ k → k ≤ ⌊α i*n⌋₊ →
    2^(k-1) ≤ j → j < 2^k →
    ⌊c * (2:ℝ)^(α i*n-k) * u.demand i n k⌋₊ ≤ (dyadicCell (A i) n k j).card

/-- Signed sums, used in Lemma 3.1: the singled-out coordinate is positive and all others
have negative sign. Only ordinary-sum uniqueness of A is assumed. -/
theorem signed_tuple_injective {r : ℕ} {A : Fin r → Set ℕ} (hu : UniqueSumsFamily A)
    (i : Fin r) : Function.Injective (fun x : (j : Fin r) → A j =>
       ((x i).val : ℤ) - ∑ j ∈ Finset.univ.erase i, ((x j).val : ℤ)) := by
  intro x y he
  let a := fun j => if j=i then x j else y j
  let b := fun j => if j=i then y j else x j
  have hA : ∑ j, ((a j).val : ℤ) = (x i).val + ∑ j ∈ Finset.univ.erase i, ((y j).val : ℤ) := by
    rw [←Finset.add_sum_erase Finset.univ (fun j => ((a j).val:ℤ)) (Finset.mem_univ i)]
    simp only [a, ↓reduceIte]; congr 1; apply Finset.sum_congr rfl
    intro j hj; simp [Finset.ne_of_mem_erase hj]
  have hB : ∑ j, ((b j).val : ℤ) = (y i).val + ∑ j ∈ Finset.univ.erase i, ((x j).val : ℤ) := by
    rw [←Finset.add_sum_erase Finset.univ (fun j => ((b j).val:ℤ)) (Finset.mem_univ i)]
    simp only [b, ↓reduceIte]; congr 1; apply Finset.sum_congr rfl
    intro j hj; simp [Finset.ne_of_mem_erase hj]
  have H : ∑ j, ((a j).val : ℤ) = ∑ j, ((b j).val : ℤ) := by
    rw [hA,hB]; dsimp only at he; omega
  have hab : a=b := hu (by exact_mod_cast H)
  funext j
  have hh := congrFun hab j
  by_cases hj : j=i
  · simpa [a,b,hj] using hh
  · simpa [a,b,hj] using hh.symm

end UniqueSums
