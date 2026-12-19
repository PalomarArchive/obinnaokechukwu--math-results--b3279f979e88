module

public import PositiveSquareEnergy.CycleMatchings
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Permutations contributing to a cycle determinant

A move that does not return forces every subsequent move to continue in
the same direction. The remaining permutations are precisely the products
of adjacent transpositions indexed by matchings, as used in `eq:match`.
-/

namespace PositiveSquareEnergy

open Equiv Finset

variable {n : ℕ} [NeZero n]

/-- All moves either stay at the vertex or follow a cyclic neighbour. -/
def FollowsCycle (σ : Perm (Fin n)) : Prop :=
  ∀ i, σ i = i ∨ σ i = i + 1 ∨ σ i = i - 1

private theorem next_ne_self (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro he
  have ho : (1 : Fin n) = 0 := by simpa using he
  have hv := congrArg Fin.val ho
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private theorem prev_ne_next (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i + 1 := by
  intro he
  have ho : (1 : Fin n) + 1 = 0 := by
    have h := sub_eq_iff_eq_add.mp he
    rwa [add_assoc, left_eq_add] at h
  have hv := congrArg Fin.val ho
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private theorem matching_involutive {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    Function.Involutive (fun i => if i ∈ Q then i + 1 else if i - 1 ∈ Q then i - 1 else i) := by
  intro i
  by_cases hi : i ∈ Q
  · simp [hi, mem_cycleMatchings.mp hQ i hi]
  · by_cases hp : i - 1 ∈ Q <;> simp [hi, hp]

/-- Swap the two endpoints of each matched edge, fixing uncovered vertices. -/
def cycleMatchingPerm {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun i => if i ∈ Q then i + 1 else if i - 1 ∈ Q then i - 1 else i)
    (by exact matching_involutive hQ)

theorem cycleMatchingPerm_apply {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) (i : Fin n) :
    cycleMatchingPerm hQ i = if i ∈ Q then i + 1 else if i - 1 ∈ Q then i - 1 else i := rfl

theorem cycleMatchingPerm_sq {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    cycleMatchingPerm hQ ^ 2 = 1 := by
  rw [pow_two]
  exact Perm.ext (matching_involutive hQ)

/-- The matching permutation contributes one negative sign per transposition. -/
theorem sign_cycleMatchingPerm (hn : 3 ≤ n) {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    Perm.sign (cycleMatchingPerm hQ) = (-1) ^ Q.card := by
  have e : Function.fixedPoints (cycleMatchingPerm hQ) ≃ ↥(cycleUncovered Q) := by
    apply Equiv.subtypeEquivRight
    intro i
    rw [Function.mem_fixedPoints_iff, cycleMatchingPerm_apply, mem_cycleUncovered]
    have hprev : i - 1 ≠ i := fun he => next_ne_self hn i (sub_eq_iff_eq_add.mp he).symm
    split_ifs <;> simp_all only [next_ne_self hn i, not_true_eq_false, not_false_eq_true,
      and_true, false_and, and_false]
  have hc := Fintype.card_congr e
  rw [Perm.sign_of_pow_two_eq_one (cycleMatchingPerm_sq hQ), Fintype.card_fin, hc,
    Fintype.card_coe]
  have hcard := card_cycleUncovered_add hQ
  rw [show (n - (cycleUncovered Q).card) / 2 = Q.card by omega]

private theorem forward_returns (hn : 3 ≤ n) {σ : Perm (Fin n)} (hσ : FollowsCycle σ)
    (hf : σ ≠ finRotate n) (i : Fin n) (hi : σ i = i + 1) : σ (i + 1) = i := by
  by_contra hno
  let P (j : Fin n) := σ j = j + 1 ∧ σ (j + 1) ≠ j
  have step (j : Fin n) (hj : P j) : P (j + 1) := by
    constructor
    · rcases hσ (j + 1) with h | h | h
      · exact (next_ne_self hn j (σ.injective (h.trans hj.1.symm))).elim
      · exact h
      · exact (hj.2 (by simpa using h)).elim
    · intro he
      have h := σ.injective (he.trans hj.1.symm)
      exact prev_ne_next hn (j + 1) (by rw [add_sub_cancel_right, h])
  have hi' (k : ℕ) : P ((finRotate n)^[k] i) := by
    induction k with
    | zero => exact ⟨hi, hno⟩
    | succ k ih =>
      rw [Function.iterate_succ', Function.comp_apply, finRotate_apply]
      exact step _ ih
  apply hf
  apply Perm.ext
  intro j
  have hj := hi' (j - i).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at hj
  exact hj.1.trans (finRotate_apply _).symm

private theorem backward_returns (hn : 3 ≤ n) {σ : Perm (Fin n)} (hσ : FollowsCycle σ)
    (hb : σ ≠ (finRotate n)⁻¹) (i : Fin n) (hi : σ i = i - 1) : σ (i - 1) = i := by
  have hlocal : FollowsCycle σ⁻¹ := by
    intro j
    have he := hσ (σ⁻¹ j)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at he
    rcases he with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (eq_sub_iff_add_eq.mpr h.symm))
    · exact Or.inr (Or.inl (eq_add_of_sub_eq h.symm))
  have hne : σ⁻¹ ≠ finRotate n := fun h => hb (by rw [← h, inv_inv])
  have he : σ⁻¹ (i - 1) = i - 1 + 1 := by
    rw [sub_add_cancel, ← hi]
    exact σ.symm_apply_apply i
  have hr := forward_returns hn hlocal hne (i - 1) he
  rw [sub_add_cancel] at hr
  rw [← hr]
  exact σ.apply_symm_apply i

/-- The only local permutations beyond the matching involutions are the two rotations. -/
theorem cycle_perm_trichotomy (hn : 3 ≤ n) {σ : Perm (Fin n)} (hσ : FollowsCycle σ) :
    σ = finRotate n ∨ σ = (finRotate n)⁻¹ ∨
      ∃ (Q : Finset (Fin n)) (hQ : Q ∈ cycleMatchings n), σ = cycleMatchingPerm hQ := by
  by_cases hf : σ = finRotate n
  · exact Or.inl hf
  by_cases hb : σ = (finRotate n)⁻¹
  · exact Or.inr (Or.inl hb)
  let Q := univ.filter (fun i => σ i = i + 1)
  have mem (i : Fin n) : i ∈ Q ↔ σ i = i + 1 := by simp [Q]
  have hQ : Q ∈ cycleMatchings n := by
    refine mem_cycleMatchings.mpr fun i hi hj => prev_ne_next hn (i + 1) ?_
    rw [add_sub_cancel_right]
    exact (forward_returns hn hσ hf i ((mem i).mp hi)).symm.trans ((mem _).mp hj)
  refine Or.inr (Or.inr ⟨Q, hQ, ?_⟩)
  apply Perm.ext
  intro i
  rw [cycleMatchingPerm_apply]
  split
  · exact (mem _).mp ‹_›
  · rename_i hi
    split
    · rename_i hp
      have h := forward_returns hn hσ hf (i - 1) ((mem _).mp hp)
      rwa [sub_add_cancel] at h
    · rename_i hp
      rcases hσ i with h | h | h
      · exact h
      · exact (hi ((mem _).mpr h)).elim
      · exact (hp ((mem _).mpr (by rw [sub_add_cancel]; exact backward_returns hn hσ hb i h))).elim

private theorem distinct_rotations (hn : 3 ≤ n) : (finRotate n)⁻¹ ≠ finRotate n := by
  intro he
  apply prev_ne_next hn (0 : Fin n)
  exact (finRotate_symm_apply _).symm.trans ((Equiv.congr_fun he _).trans (finRotate_apply _))

private theorem matching_not_rotation (hn : 3 ≤ n) {Q : Finset (Fin n)}
    (hQ : Q ∈ cycleMatchings n) :
    cycleMatchingPerm hQ ≠ finRotate n ∧ cycleMatchingPerm hQ ≠ (finRotate n)⁻¹ := by
  have hi : (cycleMatchingPerm hQ)⁻¹ = cycleMatchingPerm hQ := by
    rw [inv_eq_iff_mul_eq_one, ← pow_two, cycleMatchingPerm_sq]
  have hf : cycleMatchingPerm hQ ≠ finRotate n := by
    intro he
    rw [he] at hi
    exact distinct_rotations hn hi
  exact ⟨hf, fun he => hf (by rw [← hi, he, inv_inv])⟩

private theorem matching_starts (hn : 3 ≤ n) {Q : Finset (Fin n)}
    (hQ : Q ∈ cycleMatchings n) (i : Fin n) :
    cycleMatchingPerm hQ i = i + 1 ↔ i ∈ Q := by
  rw [cycleMatchingPerm_apply]
  by_cases hi : i ∈ Q
  · simp [hi]
  · by_cases hp : i - 1 ∈ Q <;> simp [hi, hp, prev_ne_next hn i, (next_ne_self hn i).symm]

/-- Split a supported permutation sum into all matchings and the two full orientations. -/
theorem sum_cycle_perms (hn : 3 ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Perm (Fin n) → M) (g : Finset (Fin n) → M)
    (hz : ∀ σ, ¬ FollowsCycle σ → f σ = 0)
    (hg : ∀ Q (hQ : Q ∈ cycleMatchings n), f (cycleMatchingPerm hQ) = g Q) :
    ∑ σ, f σ = (∑ Q ∈ cycleMatchings n, g Q) + f (finRotate n) + f ((finRotate n)⁻¹) := by
  classical
  let S := univ.filter (FollowsCycle (n := n))
  have mem (σ : Perm (Fin n)) : σ ∈ S ↔ FollowsCycle σ := by simp [S]
  have hs : ∑ σ ∈ S, f σ = ∑ σ, f σ :=
    sum_subset (subset_univ _) fun σ _ h => hz σ (mt (mem _).mpr h)
  have hf : finRotate n ∈ S := (mem _).mpr fun i => Or.inr (Or.inl (finRotate_apply i))
  have hb : (finRotate n)⁻¹ ∈ S.erase (finRotate n) := by
    exact mem_erase.mpr ⟨distinct_rotations hn, (mem _).mpr fun i =>
      Or.inr (Or.inr (finRotate_symm_apply i))⟩
  have hm : (∑ Q ∈ cycleMatchings n, g Q) =
      ∑ σ ∈ (S.erase (finRotate n)).erase ((finRotate n)⁻¹), f σ := by
    refine sum_bij (fun Q hQ => cycleMatchingPerm hQ) ?_ ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨h₁, h₂⟩ := matching_not_rotation hn hQ
      refine mem_erase.mpr ⟨h₂, mem_erase.mpr ⟨h₁, (mem _).mpr ?_⟩⟩
      intro i
      rw [cycleMatchingPerm_apply]
      split_ifs <;> simp
    · intro Q hQ P hP he
      ext i
      rw [← matching_starts hn hQ i, ← matching_starts hn hP i, he]
    · intro σ h
      obtain ⟨h₂, h⟩ := mem_erase.mp h
      obtain ⟨h₁, h⟩ := mem_erase.mp h
      obtain ⟨Q, hQ, he⟩ := ((cycle_perm_trichotomy hn ((mem σ).mp h)).resolve_left h₁).resolve_left h₂
      exact ⟨Q, hQ, he.symm⟩
    · exact fun Q hQ => (hg Q hQ).symm
  rw [← hs, ← add_sum_erase S f hf, ← add_sum_erase _ f hb, ← hm]
  ac_rfl

omit [NeZero n] in
/-- At odd length both directed full cycles are even permutations. -/
theorem sign_cycle_rotations (ho : Odd n) :
    Perm.sign (finRotate n) = 1 ∧ Perm.sign ((finRotate n)⁻¹) = 1 := by
  have he : Even (n - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  rw [Perm.sign_inv, sign_finRotate, he.neg_one_pow]
  exact ⟨rfl, rfl⟩

end PositiveSquareEnergy
