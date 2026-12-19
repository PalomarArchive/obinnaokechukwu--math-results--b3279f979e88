module

public import UniqueSums.BudgetNecessity
public import UniqueSums.BalancedPositions

@[expose] public section

/-! # Integer requests and exact decomposition for the dyadic criterion
The two shallow depths are augmented only when they belong to the admissible domain.
The request count at depth k is the integer excess of the depth-k floor over twice
the next floor. It telescopes, including genuinely rounded and zero terminal entries. -/

namespace UniqueSums
open scoped BigOperators Classical

noncomputable def augmented {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) : DemandArray r α where
  demand i n k := u.demand i n k + if k≤2 ∧ k≤⌊α i*n⌋₊ then 1 else 0
  nonneg i n k := add_nonneg (u.nonneg ..) (by split <;> norm_num)
  beyond i n k hk := by rw [u.beyond i n k hk]; simp [Nat.not_le_of_lt hk]
  mono i n k l hk hkl := by
    apply add_le_add (u.mono i n k l hk hkl)
    split <;> split <;> try norm_num <;> omega

theorem augmented_budget {r : ℕ} {α : Fin r → ℝ} {u : DemandArray r α}
    (hb : BoundedBudget u) : BoundedBudget (augmented u) := by
  intro i; obtain ⟨D,hD⟩ := hb i
  refine ⟨D+2,?_⟩
  intro h N
  let S := Finset.Ioc h N
  let P := fun n : ℕ => n-h≤2 ∧ n-h≤⌊α i*n⌋₊
  change ∑ n ∈ S,(u.demand i n (n-h)+if P n then (1:ℝ) else 0) ≤ _
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  have hsub : S.filter P ⊆ Finset.Ioc h (h+2) := by
    intro n hn; obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    have hl := (Finset.mem_Ioc.mp hi).1
    exact Finset.mem_Ioc.mpr ⟨hl,by have := hp.1; omega⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ioc] at hc
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add (hD h N)
  exact_mod_cast (show (S.filter P).card ≤ 2 by omega)

noncomputable def target {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α)
    (c : ℝ) (i : Fin r) (n k : ℕ) : ℕ := ⌊c*(2:ℝ)^(α i*n-k)*u.demand i n k⌋₊

theorem target_beyond {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (c : ℝ) (i : Fin r)
    {n k : ℕ} (hk : ⌊α i*n⌋₊<k) : target u c i n k=0 := by
  simp [target,u.beyond i n k hk]

theorem target_two_le {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) {c : ℝ} (hc : 0≤c)
    (i : Fin r) (n k : ℕ) (hk : 1≤k) : 2*target u c i n (k+1) ≤ target u c i n k := by
  let p := (2:ℝ)^(α i*n-(k:ℝ))
  have hp : 0<p := Real.rpow_pos_of_pos (by norm_num) _
  have he : (2:ℝ)^(α i*n-((k+1:ℕ):ℝ))=p/2 := by
    push_cast; rw [show α i*n-(k+1:ℝ)=(α i*n-k)-1 by ring,Real.rpow_sub (by norm_num),Real.rpow_one]
  have hl := Nat.floor_le (mul_nonneg (mul_nonneg hc (show 0 ≤ p/2 by positivity)) (u.nonneg i n (k+1)))
  have hm := mul_le_mul_of_nonneg_left (u.mono i n k (k+1) hk (by omega)) (mul_nonneg hc hp.le)
  apply Nat.le_floor
  simp only [target,he,Nat.cast_mul,Nat.cast_ofNat]
  change 2*↑⌊c*(p/2)*u.demand i n (k+1)⌋₊ ≤ c*p*u.demand i n k
  nlinarith

/-- Exact binary splitting, generalized over arbitrary integer levels m. -/
theorem split_requests (m : ℕ → ℕ) (hm : ∀ k, 1≤k → 2*m (k+1)≤m k)
    {k : ℕ} (hk : 1≤k) (L : ℕ) :
    (∑ s ∈ Finset.range L,2^s*(m (k+s)-2*m (k+s+1))) + 2^L*m (k+L) = m k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have hh := hm (k+L) (by omega)
    have he : 2^L*((m (k+L) - 2*m (k+L+1)) + 2*m (k+L+1))=2^L*m (k+L) := by
      rw [Nat.sub_add_cancel hh]
    rw [Nat.mul_add] at he
    have he' : (2^L*2)*m (k+(L+1))=2^L*(2*m (k+L+1)) := by rw [Nat.mul_assoc]; congr 2
    rw [he']; omega

private theorem one_entry {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (i : Fin r) {D : ℝ}
    (hD : ∀ h N : ℕ, ∑ m ∈ Finset.Ioc h N,u.demand i m (m-h) ≤ D)
    {n k : ℕ} (hk : 1≤k) (hkn : k≤n) : u.demand i n k ≤ D := by
  let h:=n-k
  have hhn : h<n := by dsimp [h]; omega
  have hm := Finset.single_le_sum (f:=fun m => u.demand i m (m-h)) (fun m _ => u.nonneg ..)
    (Finset.mem_Ioc.mpr ⟨hhn,le_refl n⟩)
  have he : n-h=k := by dsimp [h]; omega
  exact (he ▸ hm).trans (hD h n)

/-- Positivity of a paid request guarantees at least one free switch below its top block. -/
theorem target_room {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (i : Fin r)
    {D R c : ℝ} (hD : ∀ h N : ℕ, ∑ m ∈ Finset.Ioc h N,u.demand i m (m-h) ≤ D)
    (hc : 0 ≤ c) (hsmall : c*(2:ℝ)^R*D < 1)
    {n k s : ℕ} (hk : 1≤k) (hkn : k≤n) (hbal : |(s:ℝ)-α i*n| ≤ R)
    (hm : 0<target u c i n k) : k+1≤s := by
  by_contra! h
  have hsk : (s:ℝ) ≤ k := by exact_mod_cast (show s≤k by omega)
  have hl := (abs_le.mp hbal).1
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show α i*n-k ≤ R by linarith)
  have hb := one_entry u i hD hk hkn
  have hs := mul_le_mul (mul_le_mul_of_nonneg_left hp hc) hb (u.nonneg i n k)
    (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _))
  have hpos := Nat.floor_le (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (α i*n-k))) (u.nonneg i n k))
  have hz : (1:ℝ) ≤ ↑(target u c i n k) := by exact_mod_cast hm
  unfold target at hz
  linarith

end UniqueSums
