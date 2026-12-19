module

public import UniqueSums.RegularBox

@[expose] public section

/-! # Short-difference bound, Lemma 3.1.
We bound arbitrary finite subsums and any nonnegative integer lower envelope of cell counts;
taking the cell minimum gives exactly the result in the paper. -/
namespace UniqueSums
open scoped BigOperators Classical

theorem cell_of_other_sum {h n b : ℕ} (hh : h<n) (hb : 2^(n-1) ≤ b ∧ b < 2^n) :
    let k := n-h
    2^(k-1) ≤ b/2^h ∧ b/2^h < 2^k := by
  dsimp only
  have hpos : 0 < 2^h := by positivity
  constructor
  · apply (Nat.le_div_iff_mul_le hpos).2
    rw [←pow_add]; have : n-h-1+h=n-1 := by omega
    rw [this]; exact hb.1
  · apply (Nat.div_lt_iff_lt_mul hpos).2
    rw [←pow_add, Nat.sub_add_cancel hh.le]
    exact hb.2

theorem finite_short_differences {r : ℕ} (hr : 2 ≤ r) {A : Fin r → Set ℕ} {α : Fin r → ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (hreg : Regular A α) (hu : UniqueSumsFamily A) (i : Fin r) :
    ∃ n₀ : ℕ, ∃ K > (0:ℝ), ∀ (h : ℕ) (S : Finset ℕ) (m : ℕ → ℕ),
    (∀ n ∈ S, n₀≤n ∧ h<n) →
    (∀ n ∈ S, ∀ j, 2^(n-h-1)≤j → j<2^(n-h) → m n ≤ (dyadicCell (A i) n (n-h) j).card) →
    ∑ n ∈ S, (2:ℝ)^((1-α i)*n-(h:ℝ))*(m n) ≤ K := by
  obtain ⟨d,hd,n₀,B,hB⟩ := regular_boxes hr hα hs hreg i
  refine ⟨n₀,2/d,by positivity,?_⟩
  intro h S m hS hmin
  have fall := all_shell_window hu i h S B
    (fun n hn => (hB n (hS n hn).1).1)
    (fun n hn => (hB n (hS n hn).1).2.2)
  have hc (n) (hn : n ∈ S) (v) (hv : v ∈ B n) : m n ≤ (aligned (A i) h (othersSum i v)).card := by
    have hrange := (hB n (hS n hn).1).2.2 v hv
    obtain ⟨hl,hh⟩ := cell_of_other_sum (hS n hn).2 hrange.2.2
    have hh' := hmin n hn _ hl hh
    simpa only [dyadicCell,Nat.sub_sub_self (hS n hn).2.le, aligned] using hh'
  have htotal : ∑ n ∈ S, (B n).card*m n < 2^(h+1) := by
    apply lt_of_le_of_lt _ fall
    apply Finset.sum_le_sum
    intro n hn
    simpa using (Finset.sum_le_sum (s := B n) (f := fun _ => m n)
      (g := fun v => (aligned (A i) h (othersSum i v)).card) (fun v hv => hc n hn v hv))
  have hr' : ∑ n ∈ S, ((B n).card:ℝ)*(m n) < (2:ℝ)^(h+1) := by exact_mod_cast htotal
  have hex (n : ℕ) : ((2:ℝ)^((1-α i)*n-(h:ℝ)) * (m n)) * (d*2^h) =
      d*(2:ℝ)^((1-α i)*n)*(m n) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    field_simp
  have he : (∑ n ∈ S, (2:ℝ)^((1-α i)*n-(h:ℝ))*(m n)) * (d*2^h) ≤
      ∑ n ∈ S, ((B n).card:ℝ)*(m n) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    rw [hex]
    exact mul_le_mul_of_nonneg_right (hB n (hS n hn).1).2.1 (Nat.cast_nonneg _)
  have hpos : 0 < d*(2:ℝ)^h := by positivity
  apply le_of_mul_le_mul_right _ hpos
  exact (he.trans hr'.le).trans (by rw [pow_succ]; field_simp; ring_nf; rfl)

end UniqueSums
