module
public import Patience.ButsonSmoothCount
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Associated

/-! Square-free products of small primes give the elementary combinatorial
friable-count lower bound (Hildebrand–Tenenbaum, §1, around (1.17)). -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem mem_of_prime_dvd_prime_product {s : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hs : ∀ q ∈ s, Nat.Prime q) (hd : p ∣ ∏ q ∈ s, q) : p∈s := by
  obtain ⟨q,hq,hd⟩ := ((_root_.Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) id).mp hd)
  have h := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd
  exact h ▸ hq

private theorem prod_injOn_primesLE (B : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ Nat.primesLE B) (ht : t ⊆ Nat.primesLE B)
    (h : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s=t := by
  have hprime {u : Finset ℕ} (hu : u ⊆ Nat.primesLE B) (p : ℕ) (hp : p∈u) : p.Prime :=
    (Nat.mem_primesLE.mp (hu hp)).2
  apply Subset.antisymm
  · intro p hp
    have hd := Finset.dvd_prod_of_mem id hp
    change p ∣ ∏ q ∈ s, q at hd
    rw [h] at hd
    exact mem_of_prime_dvd_prime_product (hprime hs p hp) (hprime ht) hd
  · intro p hp
    have hd := Finset.dvd_prod_of_mem id hp
    change p ∣ ∏ q ∈ t, q at hd
    rw [← h] at hd
    exact mem_of_prime_dvd_prime_product (hprime ht p hp) (hprime hs) hd

/-- Every size-r set of distinct primes up to B gives a distinct positive
B-friable integer at most B^r. This counts actual members of friables. -/
theorem friables_prime_choose_le {B r N : ℕ} {y : ℝ} (hy : (B:ℝ) ≤ y)
    (hN : B^r ≤ N) : (Nat.primeCounting B).choose r ≤ (friables N y).card := by
  classical
  let S := (Nat.primesLE B).powersetCard r
  let f : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hcard : S.card = (Nat.primeCounting B).choose r := by
    simp [S, Nat.primesLE_card_eq_primeCounting]
  rw [← hcard]
  have hf : ∀ s ∈ S, f s ∈ friables N y := by
    intro s hs
    obtain ⟨hsub,hr⟩ := Finset.mem_powersetCard.mp hs
    have hp (p : ℕ) (h : p∈s) := Nat.mem_primesLE.mp (hsub h)
    have H : f s ≤ B^r := by
      dsimp only [f]
      exact (Finset.prod_le_pow_card _ _ _ (fun p h => (hp p h).1)).trans_eq (by rw [hr])
    have hp0 : 0<f s := Finset.prod_pos fun p h => (hp p h).2.pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (H.trans hN)),hp0,?_⟩
    intro p hp' hd
    exact (by exact_mod_cast (hp p (mem_of_prime_dvd_prime_product hp'
      (fun q h => (hp q h).2) hd)).1 : (p:ℝ)≤B).trans hy
  refine Finset.card_le_card_of_injOn f hf ?_
  intro s hs t ht hst
  exact prod_injOn_primesLE B s t (Finset.mem_powersetCard.mp hs).1
    (Finset.mem_powersetCard.mp ht).1 hst

end
end Patience.Sharp
