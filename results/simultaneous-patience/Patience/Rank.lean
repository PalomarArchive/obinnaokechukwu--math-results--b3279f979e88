module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Order statistics of a finite strategy

Ranks are one-based. Only positive coordinates count, and distinct actions of equal
probability are counted separately. Missing ranks, including rank zero, have zero cost.
-/

@[expose] public section
noncomputable section
namespace Patience

variable {ι : Type*} [Fintype ι]

/-- Actions assigned strictly positive mass. -/
def positiveSupport (p : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < p i)

/-- Positive coordinates in increasing order, with repetitions. -/
def positiveCoords (p : ι → ℝ) : List ℝ :=
  ((positiveSupport p).val.map p).sort (· ≤ ·)

/-- The one-based order statistic, zero when the rank is absent. -/
def rankProb (p : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((positiveCoords p)[k]?).getD 0

/-- Cost of the one-based rank. In particular, rank one gives patience. -/
def rankCost (p : ι → ℝ) (k : ℕ) : ℝ := (rankProb p k)⁻¹

variable (p : ι → ℝ)

@[simp] theorem mem_positiveSupport (i : ι) : i ∈ positiveSupport p ↔ 0 < p i := by
  simp [positiveSupport]

/-- Multiset equality records multiplicities as well as the coordinate values. -/
theorem coe_positiveCoords :
    ((positiveCoords p : List ℝ) : Multiset ℝ) = (positiveSupport p).val.map p :=
  Multiset.sort_eq _ _

@[simp] theorem length_positiveCoords : (positiveCoords p).length = (positiveSupport p).card := by
  simp only [positiveCoords, Multiset.length_sort, Multiset.card_map, Finset.card_val]

theorem pairwise_positiveCoords : (positiveCoords p).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem mem_positiveCoords {x : ℝ} : x ∈ positiveCoords p ↔ ∃ i, 0 < p i ∧ p i = x := by
  simp [positiveCoords]

theorem pos_of_mem_positiveCoords {x : ℝ} (hx : x ∈ positiveCoords p) : 0 < x := by
  obtain ⟨i, hi, rfl⟩ := (mem_positiveCoords p).1 hx
  exact hi

@[simp] theorem rankProb_zero : rankProb p 0 = 0 := rfl

theorem rankProb_succ_of_lt {k : ℕ} (hk : k < (positiveCoords p).length) :
    rankProb p (k+1) = (positiveCoords p)[k] := by simp only [rankProb, getElem?_pos (positiveCoords p) k hk, Option.getD_some]

theorem rankProb_succ_pos {k : ℕ} (hk : k < (positiveCoords p).length) :
    0 < rankProb p (k+1) := by
  rw [rankProb_succ_of_lt p hk]
  exact pos_of_mem_positiveCoords p (List.getElem_mem ..)

theorem rankCost_succ_eq {k : ℕ} (hk : k < (positiveCoords p).length) :
    rankCost p (k+1) = 1 / (positiveCoords p)[k] := by
  rw [rankCost, rankProb_succ_of_lt p hk, one_div]

theorem rankCost_eq_zero_of_lt {k : ℕ} (hk : (positiveSupport p).card < k) :
    rankCost p k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have hk' : (positiveCoords p).length ≤ k := by rw [length_positiveCoords]; omega
    simp [rankCost, rankProb, List.getElem?_eq_none hk']

theorem sum_positiveCoords (hp : ∀ i, 0 ≤ p i) : (positiveCoords p).sum = ∑ i, p i := by
  classical
  calc
    _ = (((positiveCoords p : List ℝ) : Multiset ℝ)).sum := rfl
    _ = ∑ i ∈ positiveSupport p, p i := by rw [coe_positiveCoords]; rfl
    _ = ∑ i, p i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact le_antisymm (le_of_not_gt (fun h => hi ((mem_positiveSupport p i).2 h))) (hp i)

/-- Valid successive ranks are monotone, regardless of ties. -/
theorem rankProb_succ_mono {i j : ℕ} (hij : i ≤ j) (hj : j < (positiveCoords p).length) :
    rankProb p (i+1) ≤ rankProb p (j+1) := by
  have hi := lt_of_le_of_lt hij hj
  rw [rankProb_succ_of_lt p hi, rankProb_succ_of_lt p hj]
  apply (pairwise_positiveCoords p).rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)
  exact hij

/-- The total mass on the smallest ranks is bounded by the largest of them
times their number; this is the first half of the rank comparison in §2. -/
theorem sum_take_le_rankProb {k : ℕ} (hk : k < (positiveCoords p).length) :
    ((positiveCoords p).take (k+1)).sum ≤ ((k+1 : ℕ) : ℝ) * rankProb p (k+1) := by
  let l := positiveCoords p
  have hlen : (l.take (k+1)).length = k+1 := by rw [List.length_take]; exact Nat.min_eq_left hk
  have bound : ∀ x ∈ l.take (k+1), x ≤ rankProb p (k+1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjk : j ≤ k := by omega
    have hjl : j < (positiveCoords p).length := lt_of_le_of_lt hjk hk
    simpa [l, rankProb_succ_of_lt p hjl] using rankProb_succ_mono p hjk hk
  simpa only [hlen, nsmul_eq_mul] using
    (l.take (k+1)).sum_le_length_nsmul (rankProb p (k+1)) bound

/-- If every retained coordinate is at most the omitted mass times a factor
`D`, then the rank cost is at most `(k+1) * (1 + b*D)` for `b` retained
coordinates. The replacement-minor argument supplies this premise in §2. -/
theorem rankCost_le_of_retained_le {k : ℕ} (hk : k < (positiveCoords p).length)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) {D : ℝ} (hD : 0 ≤ D)
    (hret : ∀ x ∈ (positiveCoords p).drop (k+1), x ≤ ((positiveCoords p).take (k+1)).sum * D) :
    rankCost p (k+1) ≤ ((k+1 : ℕ) : ℝ) * (1 + (((positiveCoords p).length - (k+1) : ℕ) : ℝ) * D) := by
  let l := positiveCoords p
  let a := (l.take (k+1)).sum
  let b : ℝ := (l.length - (k+1) : ℕ)
  have hs : (l.take (k+1)).sum + (l.drop (k+1)).sum = 1 := by
    rw [← List.sum_append, List.take_append_drop, sum_positiveCoords p hp, hn]
  have hrem : (l.drop (k+1)).sum ≤ b * (a * D) := by
    simpa [b, a, nsmul_eq_mul] using (l.drop (k+1)).sum_le_length_nsmul (a*D) hret
  have hpos := rankProb_succ_pos p hk
  have hnon : 0 ≤ 1 + b*D := by dsimp [b]; positivity
  have hsum : 1 ≤ a * (1 + b*D) := by
    change a + (l.drop (k+1)).sum = 1 at hs
    linarith only [hs, hrem, mul_assoc b a D, mul_comm b a, mul_add a 1 (b*D),
      mul_assoc a b D, mul_one a]
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_right (sum_take_le_rankProb p hk) hnon)
  change (rankProb p (k+1))⁻¹ ≤ ((k+1 : ℕ) : ℝ) * (1 + b*D)
  rw [← one_div, div_le_iff₀ hpos]
  linarith only [hfinal, mul_assoc ((k+1 : ℕ) : ℝ) (rankProb p (k+1)) (1+b*D),
    mul_comm (rankProb p (k+1)) (1+b*D),
    mul_assoc ((k+1 : ℕ) : ℝ) (1+b*D) (rankProb p (k+1))]

/-- A ranking of the actual positive actions. The chosen order among ties is
immaterial, but retaining action labels permits partitioning matrix columns. -/
def rankedActions (p : ι → ℝ) : List ι :=
  (positiveSupport p).toList.mergeSort (fun i j => decide (p i ≤ p j))

theorem rankedActions_perm : (rankedActions p).Perm (positiveSupport p).toList :=
  List.mergeSort_perm _ _

theorem nodup_rankedActions : (rankedActions p).Nodup :=
  (rankedActions_perm p).nodup_iff.2 (Finset.nodup_toList _)

theorem mem_rankedActions {i : ι} : i ∈ rankedActions p ↔ 0 < p i := by
  rw [(rankedActions_perm p).mem_iff, Finset.mem_toList, mem_positiveSupport]

theorem map_rankedActions : (rankedActions p).map p = positiveCoords p := by
  unfold rankedActions positiveCoords
  rw [List.map_mergeSort (s := fun x y : ℝ => decide (x ≤ y)) (fun _ _ _ _ => rfl)]
  rw [← Finset.coe_toList (positiveSupport p)]
  rfl

theorem length_rankedActions : (rankedActions p).length = (positiveSupport p).card := by
  simpa using congrArg List.length (map_rankedActions p)

/-- `k` smallest positive actions (or all if fewer are available). -/
def smallActions (p : ι → ℝ) (k : ℕ) : Finset ι := by
  classical exact ((rankedActions p).take k).toFinset

/-- The complement of the smallest `k` within the positive support. -/
def largeActions (p : ι → ℝ) (k : ℕ) : Finset ι := by
  classical exact ((rankedActions p).drop k).toFinset

theorem card_smallActions {k : ℕ} (hk : k ≤ (positiveSupport p).card) :
    (smallActions p k).card = k := by
  classical
  change ((rankedActions p).take k).toFinset.card = k
  rw [List.toFinset_card_of_nodup ((nodup_rankedActions p).sublist (List.take_sublist ..)),
    List.length_take, length_rankedActions, Nat.min_eq_left hk]

theorem card_largeActions (k : ℕ) :
    (largeActions p k).card = (positiveSupport p).card - k := by
  classical
  change ((rankedActions p).drop k).toFinset.card = _
  rw [List.toFinset_card_of_nodup ((nodup_rankedActions p).sublist (List.drop_sublist ..)),
    List.length_drop, length_rankedActions]

theorem disjoint_small_large (k : ℕ) : Disjoint (smallActions p k) (largeActions p k) := by
  classical
  have hnd : (((rankedActions p).take k) ++ ((rankedActions p).drop k)).Nodup := by
    simpa using nodup_rankedActions p
  rw [Finset.disjoint_left]
  intro i hi hj
  exact hnd.disjoint (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)

theorem union_small_large (k : ℕ) [DecidableEq ι] :
    smallActions p k ∪ largeActions p k = positiveSupport p := by
  classical
  ext i
  simp only [Finset.mem_union, smallActions, largeActions, List.mem_toFinset]
  rw [← List.mem_append, List.take_append_drop, mem_rankedActions, mem_positiveSupport]

theorem le_rankProb_of_mem_smallActions {k : ℕ} (hk : k < (positiveCoords p).length)
    {i : ι} (hi : i ∈ smallActions p (k+1)) : p i ≤ rankProb p (k+1) := by
  classical
  have him : i ∈ (rankedActions p).take (k+1) := List.mem_toFinset.mp hi
  have hv : p i ∈ (positiveCoords p).take (k+1) := by
    rw [← map_rankedActions, ← List.map_take]
    exact List.mem_map_of_mem him
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hv
  have hjk : j ≤ k := by
    rw [List.length_take] at hj; omega
  have hjl : j < (positiveCoords p).length := lt_of_le_of_lt hjk hk
  rw [← heq, List.getElem_take, ← rankProb_succ_of_lt p hjl]
  exact rankProb_succ_mono p hjk hk


theorem sum_smallActions (k : ℕ) :
    (∑ i ∈ smallActions p k, p i) = ((positiveCoords p).take k).sum := by
  classical
  unfold smallActions
  rw [List.sum_toFinset p ((nodup_rankedActions p).sublist (List.take_sublist ..)),
    List.map_take, map_rankedActions]

/-- Action-indexed form for the Cramer's rule estimate: the retained
coordinates are labelled columns, even in the presence of tied probabilities. -/
theorem rankCost_le_of_large_le {k : ℕ} (hk : k < (positiveSupport p).card)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) {D : ℝ} (hD : 0 ≤ D)
    (hret : ∀ i ∈ largeActions p (k+1), p i ≤ (∑ j ∈ smallActions p (k+1), p j) * D) :
    rankCost p (k+1) ≤ ((k+1 : ℕ) : ℝ) * (1 + (((positiveSupport p).card - (k+1) : ℕ) : ℝ) * D) := by
  classical
  rw [← length_positiveCoords] at hk ⊢
  apply rankCost_le_of_retained_le p hk hp hn hD
  intro x hx
  rw [← map_rankedActions, ← List.map_drop] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [← sum_smallActions]
  exact hret i (List.mem_toFinset.mpr hi)


theorem rankProb_le_of_mem_largeActions {k : ℕ} (hk : k < (positiveCoords p).length)
    {i : ι} (hi : i ∈ largeActions p k) : rankProb p (k+1) ≤ p i := by
  classical
  have him : i ∈ (rankedActions p).drop k := List.mem_toFinset.mp hi
  have hv : p i ∈ (positiveCoords p).drop k := by
    rw [← map_rankedActions, ← List.map_drop]
    exact List.mem_map_of_mem him
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hv
  rw [List.length_drop] at hj
  have hjl : k + j < (positiveCoords p).length := by omega
  rw [← heq, List.getElem_drop, ← rankProb_succ_of_lt p hjl]
  exact rankProb_succ_mono p (Nat.le_add_right _ _) hjl

/-- An available order statistic is below a threshold exactly when sufficiently
many distinct positive-probability actions have mass at most that threshold. -/
theorem rankProb_succ_le_iff_count {k : ℕ} (hk : k < (positiveSupport p).card) (t : ℝ) :
    rankProb p (k+1) ≤ t ↔ k+1 ≤ ((positiveSupport p).filter (fun i => p i ≤ t)).card := by
  classical
  have hk' : k < (positiveCoords p).length := by simpa only [length_positiveCoords] using hk
  constructor
  · intro h
    rw [← card_smallActions p (k := k+1) hk]
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨?_, (le_rankProb_of_mem_smallActions p hk' hi).trans h⟩
    rw [← union_small_large p (k+1)]
    exact Finset.mem_union_left _ hi
  · intro h
    by_contra! ht
    have hs : (positiveSupport p).filter (fun i => p i ≤ t) ⊆ smallActions p k := by
      intro i hi
      have ⟨hpos, hle⟩ := Finset.mem_filter.mp hi
      rw [← union_small_large p k, Finset.mem_union] at hpos
      exact hpos.resolve_right fun hbig => (not_le_of_gt ht) ((rankProb_le_of_mem_largeActions p hk' hbig).trans hle)
    have hcard := Finset.card_le_card hs
    rw [card_smallActions p (Nat.le_of_lt hk)] at hcard
    omega

/-- Positivity and an attaining action characterize the smallest mass; other
positive coordinates may tie at the minimum. -/
theorem rankProb_one_eq_of_min {a : ℝ} (ha : 0 < a) (hex : ∃ i, p i = a)
    (hmin : ∀ i, 0 < p i → a ≤ p i) : rankProb p 1 = a := by
  obtain ⟨i, hi⟩ := hex
  have hmem : a ∈ positiveCoords p := (mem_positiveCoords p).2 ⟨i, hi ▸ ha, hi⟩
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  have hl : 0 < (positiveCoords p).length := Nat.zero_lt_of_lt hj
  have hu := rankProb_succ_mono p (Nat.zero_le j) hj
  rw [rankProb_succ_of_lt p hj, heq] at hu
  apply le_antisymm hu
  rw [rankProb_succ_of_lt p hl]
  obtain ⟨i', hpos, hi'⟩ := (mem_positiveCoords p).mp (List.getElem_mem ..)
  rw [← hi']
  exact hmin i' hpos


section Extension
variable {κ : Type*} [Fintype κ]

/-- Adding unused actions leaves the multiset of positive probabilities unchanged. -/
theorem positiveSupport_padZeros :
    positiveSupport (Sum.elim p (fun _ : κ => (0 : ℝ))) =
      (positiveSupport p).map Function.Embedding.inl := by
  classical
  ext x
  cases x <;> simp [Finset.mem_map]

theorem positiveCoords_padZeros :
    positiveCoords (Sum.elim p (fun _ : κ => (0 : ℝ))) = positiveCoords p := by
  unfold positiveCoords
  rw [positiveSupport_padZeros]
  simp [Finset.map_val, Multiset.map_map, Function.comp_def]

theorem rankCost_padZeros (k : ℕ) :
    rankCost (Sum.elim p (fun _ : κ => (0 : ℝ))) k = rankCost p k := by
  cases k <;> simp [rankCost, rankProb, positiveCoords_padZeros]

end Extension
end Patience
