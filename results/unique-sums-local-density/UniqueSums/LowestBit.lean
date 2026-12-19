module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Lowest differing bit
The common injectivity lemma, Section 2, including the case of negative odd coefficients. -/

namespace UniqueSums

/-- One coordinate's nonzero differences have valuations only at its designated bit positions. -/
def SupportedDiffs (A : Set ℤ) (S : Set ℕ) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ A → a ≠ b → padicValInt 2 (a - b) ∈ S

/-- A finite sum with one strictly lowest term does not vanish. -/
theorem sum_ne_zero_of_unique_least {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (i : ι) (hi : f i ≠ 0)
    (h : ∀ j, j ≠ i → f j ≠ 0 → padicValInt 2 (f i) < padicValInt 2 (f j)) :
    ∑ j, f j ≠ 0 := by
  classical
  let k := padicValInt 2 (f i) + 1
  have hd : (2 : ℤ)^k ∣ ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.dvd_sum
    intro j hj
    apply (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k (f j)).2
    by_cases hz : f j = 0
    · exact Or.inl hz
    · exact Or.inr (h j (Finset.ne_of_mem_erase hj) hz)
  intro he
  have ht := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [he] at ht
  have hd' : (2 : ℤ)^k ∣ f i := by
    rw [show f i = -(∑ j ∈ Finset.univ.erase i, f j) by omega]
    exact dvd_neg.mpr hd
  have := ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k (f i)).1 hd').resolve_left hi
  exact (Nat.not_succ_le_self _) this

/-- Lemma 2.1, arbitrary finite number of summands and arbitrary odd integer coefficients. -/
theorem odd_form_injective {ι : Type*} [Fintype ι] (A : ι → Set ℤ) (S : ι → Set ℕ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, SupportedDiffs (A i) (S i)) (q : ι → ℤ) (hq : ∀ i, Odd (q i)) :
    Function.Injective (fun x : (i : ι) → A i => ∑ i, q i * (x i : ℤ)) := by
  classical
  intro x y hxy
  by_contra hne
  let t := Finset.univ.filter (fun i => x i ≠ y i)
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let f := fun i => q i * ((x i : ℤ) - y i)
  have hv (i : ι) (hi : x i ≠ y i) :
      padicValInt 2 (f i) = padicValInt 2 ((x i : ℤ) - y i) := by
    obtain ⟨u, hu⟩ := hq i
    have h0 : q i ≠ 0 := by omega
    have h2 : ¬(2 : ℤ) ∣ q i := by omega
    have hsub : (x i : ℤ) ≠ y i := fun h => hi (Subtype.ext h)
    rw [show f i = _ from rfl, padicValInt.mul h0 (sub_ne_zero.mpr hsub),
      padicValInt.eq_zero_of_not_dvd (p := 2) h2, zero_add]
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image (fun j => padicValInt 2 (f j)) ht
  have hi' := (Finset.mem_filter.mp hi).2
  have hmem (j : ι) (hj : x j ≠ y j) : padicValInt 2 (f j) ∈ S j := by
    rw [hv j hj]
    exact hs j (x j).2 (y j).2 (fun h => hj (Subtype.ext h))
  have hnon : f i ≠ 0 := by
    obtain ⟨u,hu⟩ := hq i
    exact mul_ne_zero (by omega) (sub_ne_zero.mpr (fun h => hi' (Subtype.ext h)))
  apply sum_ne_zero_of_unique_least f i hnon
  · intro j hji hj0
    have hj' : x j ≠ y j := by
      intro h; apply hj0; simp [f, h]
    refine lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)) ?_
    intro h
    exact (Set.disjoint_left.mp (hdis hji)) (hmem j hj') (h ▸ hmem i hi')
  · simpa only [f, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hxy

/-- Equality of the low k bits is divisibility of the difference by 2^k. -/
theorem low_bits_iff (a b k : ℕ) :
    (∀ j < k, a.testBit j = b.testBit j) ↔ ((2 : ℤ) ^ k ∣ (a : ℤ) - b) := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← Nat.modEq_iff_dvd]
  change _ ↔ b % 2 ^ k = a % 2 ^ k
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < k
    · simp [hj, h j hj]
    · simp [hj]
  · intro he j hj
    have hb := congrArg (fun n : ℕ => n.testBit j) he
    simpa [Nat.testBit_mod_two_pow, hj, eq_comm] using hb

/-- Exact agreement at all lower positions, and disparity at the valuation itself. -/
theorem first_differing_bit {a b : ℕ} (hab : a ≠ b) :
    let k := padicValInt 2 ((a : ℤ) - b)
    (∀ j < k, a.testBit j = b.testBit j) ∧ a.testBit k ≠ b.testBit k := by
  let k := padicValInt 2 ((a : ℤ) - b)
  have hlow := (low_bits_iff a b k).2 (padicValInt_dvd _)
  refine ⟨hlow, ?_⟩
  intro he
  have hall : ∀ j < k + 1, a.testBit j = b.testBit j := by
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact hlow j h
    · exact he
  have hd := (low_bits_iff a b (k+1)).1 hall
  have h0 : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  exact Nat.not_succ_le_self k (((padicValInt_dvd_iff_of_ne_one (p := 2)
    (by decide) _ _).1 hd).resolve_left h0)

/-- Causal digit rules: the free positions own the first difference of every unequal pair. -/
theorem first_bit_mem_of_causal {A : Set ℕ} {S : Set ℕ}
    (hcausal : ∀ (a : A) (b : A) (k : ℕ), k ∉ S →
      (∀ j < k, j ∈ S → a.val.testBit j = b.val.testBit j) →
      a.val.testBit k = b.val.testBit k)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    padicValInt 2 ((a : ℤ) - b) ∈ S := by
  obtain ⟨hs,hd⟩ := first_differing_bit hab
  by_contra hn
  exact hd (hcausal ⟨a,ha⟩ ⟨b,hb⟩ _ hn fun j hj _ => hs j hj)

end UniqueSums
