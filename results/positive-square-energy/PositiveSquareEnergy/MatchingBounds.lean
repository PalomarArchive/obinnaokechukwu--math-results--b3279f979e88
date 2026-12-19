module

public import PositiveSquareEnergy.MatchingRotations
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-!
# Double subdivision and the pentagon comparison

In the proof of `lem:cycle`, the injection obtained by subdividing one edge
twice preserves the number of uncovered vertices. The pentagon count and
the rotation estimate then give the weighted lower bound for all odd lengths
at least five.
-/

namespace PositiveSquareEnergy

open Finset

variable {n : ℕ} [NeZero n]

/-- Subdivide the closing edge twice, preserving all old matching starts. -/
def subdivideCycleMatching (Q : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert (if (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ : Fin n) ∈ Q then
    ⟨n + 1, by omega⟩ else ⟨n, by omega⟩) (Q.map (Fin.castAddEmb 2))

private theorem mem_subdivide_cast (Q : Finset (Fin n)) (i : Fin n) :
    Fin.castAddEmb 2 i ∈ subdivideCycleMatching Q ↔ i ∈ Q := by
  rw [subdivideCycleMatching, mem_insert, mem_map']
  refine or_iff_right ?_
  intro he
  have hv := congrArg Fin.val he
  split at hv <;> change i.val = _ at hv <;> simp only at hv <;> omega

private theorem card_subdivide (Q : Finset (Fin n)) :
    (subdivideCycleMatching Q).card = Q.card + 1 := by
  rw [subdivideCycleMatching, card_insert_of_notMem, card_map]
  intro h
  obtain ⟨i, _, he⟩ := mem_map.mp h
  have hv := congrArg Fin.val he
  split at hv <;> change i.val = _ at hv <;> simp only at hv <;> omega

omit [NeZero n] in
private theorem notMem_extra_or_old {x extra : Fin (n + 2)} (Q : Finset (Fin n))
    (hle : n ≤ x.val) (hne : x.val ≠ extra.val) :
    x ∉ insert extra (Q.map (Fin.castAddEmb 2)) := by
  intro h
  rcases mem_insert.mp h with he | h
  · exact hne (congrArg Fin.val he)
  obtain ⟨j, _, he⟩ := mem_map.mp h
  have hv : j.val = x.val := congrArg Fin.val he
  omega

theorem subdivideCycleMatching_mem (hn : 3 ≤ n) {Q : Finset (Fin n)}
    (hQ : Q ∈ cycleMatchings n) :
    subdivideCycleMatching Q ∈ cycleMatchings (n + 2) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  let extra : Fin (n + 2) := if last ∈ Q then ⟨n + 1, by omega⟩ else ⟨n, by omega⟩
  refine mem_cycleMatchings.mpr fun i hi hj => ?_
  change i ∈ insert extra (Q.map (Fin.castAddEmb 2)) at hi
  change i + 1 ∈ insert extra (Q.map (Fin.castAddEmb 2)) at hj
  rcases mem_insert.mp hi with rfl | hi
  · by_cases hlast : last ∈ Q
    · have hextra : extra.val = n + 1 := by simp [extra, hlast]
      have hz : extra + 1 = Fin.castAddEmb 2 (0 : Fin n) := by
        apply Fin.ext
        change (extra + 1).val = 0
        rw [Fin.val_add, hextra, Fin.val_one, Nat.mod_self]
      have hwrap : last + 1 = (0 : Fin n) := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), Fin.val_zero]
        change (n - 1 + 1) % n = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      change extra + 1 ∈ subdivideCycleMatching Q at hj
      rw [hz, mem_subdivide_cast, ← hwrap] at hj
      exact mem_cycleMatchings.mp hQ last hlast hj
    · have he : extra.val = n := by simp [extra, hlast]
      have hv := Fin.val_add_one_of_lt' (i := extra) (by omega)
      exact notMem_extra_or_old Q (by omega) (by omega) hj
  · obtain ⟨j, hjQ, rfl⟩ := mem_map.mp hi
    by_cases hlast : j = last
    · subst j
      have he : extra.val = n + 1 := by simp [extra, hjQ]
      have hi : (Fin.castAddEmb 2 last).val = n - 1 := rfl
      have hv := Fin.val_add_one_of_lt' (i := Fin.castAddEmb 2 last) (by omega)
      exact notMem_extra_or_old Q (by omega) (by omega) hj
    · have hlt : j.val + 1 < n := by
        have hne : j.val ≠ n - 1 := fun h => hlast (Fin.ext h)
        omega
      have hs : Fin.castAddEmb 2 j + 1 = Fin.castAddEmb 2 (j + 1) := by
        apply Fin.ext
        change (Fin.castAddEmb 2 j + 1).val = (j + 1).val
        rw [Fin.val_add_one_of_lt' (by change j.val + 1 < _; omega), Fin.val_add_one_of_lt' hlt]
        rfl
      change Fin.castAddEmb 2 j + 1 ∈ subdivideCycleMatching Q at hj
      rw [hs, mem_subdivide_cast] at hj
      exact mem_cycleMatchings.mp hQ j hjQ hj

theorem subdivideCycleMatching_injective :
    Function.Injective (subdivideCycleMatching (n := n)) := by
  intro Q R h
  ext i
  rw [← mem_subdivide_cast Q, h, mem_subdivide_cast R]

theorem card_cycleUncovered_subdivide (hn : 3 ≤ n) {Q : Finset (Fin n)}
    (hQ : Q ∈ cycleMatchings n) :
    (cycleUncovered (subdivideCycleMatching Q)).card = (cycleUncovered Q).card := by
  have he := card_cycleUncovered_add (subdivideCycleMatching_mem hn hQ)
  rw [card_subdivide] at he
  have h := card_cycleUncovered_add hQ
  omega

private theorem unit_matching_sum (n : ℕ) [NeZero n] (x : ℝ) :
    cycleMatchingSum (fun _ : Fin n => 1) (fun _ => x) =
      ∑ Q ∈ cycleMatchings n, x ^ (cycleUncovered Q).card := by
  simp [cycleMatchingSum]

/-- The unit matching sum cannot decrease when two vertices are added. -/
theorem cycleMatchingSum_unit_add_two (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    cycleMatchingSum (fun _ : Fin n => 1) (fun _ => x) ≤
      cycleMatchingSum (fun _ : Fin (n + 2) => 1) (fun _ => x) := by
  rw [unit_matching_sum, unit_matching_sum]
  let E : Finset (Fin n) ↪ Finset (Fin (n + 2)) :=
    ⟨subdivideCycleMatching, subdivideCycleMatching_injective⟩
  have hsub : (cycleMatchings n).map E ⊆ cycleMatchings (n + 2) := by
    intro R h
    obtain ⟨Q, hQ, rfl⟩ := mem_map.mp h
    exact subdivideCycleMatching_mem hn hQ
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hx.le _))
  rw [sum_map]
  refine le_of_eq (sum_congr rfl ?_)
  intro Q hQ
  exact congrArg (fun k => x ^ k) (card_cycleUncovered_subdivide hn hQ).symm

private theorem pentagon_counts :
    (cycleMatchings 5).val.map (fun Q => (cycleUncovered Q).card) =
      (([5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] : List ℕ) : Multiset ℕ) := by
  decide +kernel

theorem cycleMatchingSum_unit_five (x : ℝ) :
    cycleMatchingSum (fun _ : Fin 5 => 1) (fun _ => x) = x ^ 5 + 5 * x ^ 3 + 5 * x := by
  rw [unit_matching_sum, Finset.sum_eq_multiset_sum]
  have he := congrArg (fun s : Multiset ℕ => (s.map fun j => x ^ j).sum) pentagon_counts
  simp only [Multiset.map_map, Function.comp_def] at he
  refine he.trans ?_
  norm_num
  ring

theorem cycleMatchingSum_unit_ge_pentagon (ho : Odd n) (hn : 5 ≤ n) {x : ℝ} (hx : 0 < x) :
    x ^ 5 + 5 * x ^ 3 + 5 * x ≤
      cycleMatchingSum (fun _ : Fin n => 1) (fun _ => x) := by
  have hstep : ∀ k : ℕ, x ^ 5 + 5 * x ^ 3 + 5 * x ≤
      cycleMatchingSum (fun _ : Fin (2 * k + 5) => 1) (fun _ => x) := by
    intro k
    induction k with
    | zero => exact (cycleMatchingSum_unit_five x).symm.le
    | succ k ih => exact ih.trans (cycleMatchingSum_unit_add_two (n := 2 * k + 5) (by omega) hx)
  obtain ⟨m, hm⟩ := ho
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 5 := ⟨m - 2, by omega⟩
  subst hk
  exact hstep k

/-- The scaled pentagon lower bound for every weighted odd cycle of length at least five. -/
theorem cycleMatchingSum_ge_pentagon (ho : Odd n) (hn : 5 ≤ n) (w a : Fin n → ℝ)
    {g t : ℝ} (hg : 0 < g) (hprod : g ^ n = ∏ i, w i) (ht : 0 < t) (ha : ∀ i, t ≤ a i) :
    g ^ n * ((t / g) ^ 5 + 5 * (t / g) ^ 3 + 5 * (t / g)) ≤ cycleMatchingSum w a := by
  exact (mul_le_mul_of_nonneg_left (cycleMatchingSum_unit_ge_pentagon ho hn (div_pos ht hg))
    (pow_nonneg hg.le _)).trans (cycleMatchingSum_ge_scaled w a hg hprod ht ha)

end PositiveSquareEnergy
