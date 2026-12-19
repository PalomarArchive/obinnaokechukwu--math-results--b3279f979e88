module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

/-! # Within-chain inversions and their exact prior maxima (§2)
A point pair (i,j) with i<j and j-i a multiple of h is the pair (i,k) in the
paper, with j=i+kh. Arrays of distinct keys are represented by permutations.
-/

namespace Shellsort

variable {n : ℕ}

/-- All adjacent comparisons at distance h are in order. For h≥n the condition is vacuous. -/
def GapOrdered {α : Type*} [LE α] (h : ℕ) (A : Fin n → α) : Prop :=
  ∀ i j, j.val = i.val + h → A i ≤ A j

/-- Chain-order propagates to each positive multiple, and also to zero. -/
theorem GapOrdered.steps {α : Type*} [Preorder α] {h : ℕ} {A : Fin n → α}
    (hs : GapOrdered h A) (i : Fin n) (k : ℕ) (hk : i.val + k*h < n) :
    A i ≤ A ⟨i.val + k*h, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H : i.val + k*h < n := by
      rw [Nat.succ_mul] at hk; omega
    apply (ih H).trans
    apply hs
    simp [Nat.succ_mul, Nat.add_assoc]

/-- All reversed pairs in a single residue class, not only descents. -/
noncomputable def invPairs {α : Type*} [LT α] (h : ℕ) (A : Fin n → α) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun ij => ij.1.val < ij.2.val ∧ h ∣ (ij.2.val - ij.1.val) ∧
    A ij.2 < A ij.1

/-- The cardinality denoted inv_h in §2. -/
noncomputable def invCount {α : Type*} [LT α] (h : ℕ) (A : Fin n → α) : ℕ :=
  (invPairs h A).card

theorem invCount_ordered {α : Type*} [Preorder α] {h : ℕ} {A : Fin n → α}
    (ho : GapOrdered h A) : invCount h A = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ hij
  simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  obtain ⟨hlt, ⟨k, hk⟩, hinv⟩ := hij
  have H : i.val + k*h = j.val := by rw [Nat.mul_comm]; omega
  have he := ho.steps i k (H ▸ j.isLt)
  have hj : (⟨i.val + k*h, H ▸ j.isLt⟩ : Fin n) = j := Fin.ext H
  rw [hj] at he
  exact (not_lt_of_ge he) hinv

/-- Permutations obeying every earlier gap in the given list (repetitions permitted). -/
noncomputable def admissible (n : ℕ) (prior : List ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun A => ∀ h ∈ prior, GapOrdered h A

theorem mem_admissible_iff (prior : List ℕ) (A : Equiv.Perm (Fin n)) :
    A ∈ admissible n prior ↔ ∀ h ∈ prior, GapOrdered h A := by
  classical
  simp [admissible]

theorem admissible_nonempty (n : ℕ) (prior : List ℕ) : (admissible n prior).Nonempty := by
  refine ⟨Equiv.refl _, (mem_admissible_iff _ _).2 ?_⟩
  intro h _ i j he
  change i.val ≤ j.val
  omega

/-- Exact maximum for the pass immediately following prior. -/
noncomputable def worst (n : ℕ) (prior : List ℕ) (h : ℕ) : ℕ :=
  (admissible n prior).sup fun A => invCount h A

theorem worst_attained (n : ℕ) (prior : List ℕ) (h : ℕ) :
    ∃ A : Equiv.Perm (Fin n), (∀ b ∈ prior, GapOrdered b A) ∧
      worst n prior h = invCount h A := by
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup (admissible n prior)
    (admissible_nonempty n prior) (fun A => invCount h A)
  exact ⟨A, (mem_admissible_iff _ _).1 hA, he⟩

theorem invCount_le_worst (prior : List ℕ) (h : ℕ) (A : Equiv.Perm (Fin n))
    (hA : ∀ b ∈ prior, GapOrdered b A) : invCount h A ≤ worst n prior h :=
  Finset.le_sup (f := fun A : Equiv.Perm (Fin n) => invCount h A)
    ((mem_admissible_iff _ _).2 hA)

/-- A repeated gap carries zero charge, exactly as needed by Corollary 7. -/
theorem worst_of_mem (prior : List ℕ) {h : ℕ} (hh : h ∈ prior) :
    worst n prior h = 0 := by
  obtain ⟨A, hA, he⟩ := worst_attained n prior h
  exact he.trans (invCount_ordered (hA h hh))

/-- Rank any injective key assignment without forgetting comparisons (including a
secondary tie-break already present in the key type). -/
theorem exists_ranking {α : Type*} [LinearOrder α] (f : Fin n → α) (hf : Function.Injective f) :
    ∃ A : Equiv.Perm (Fin n), ∀ i j, A i < A j ↔ f i < f j := by
  classical
  let e := Equiv.ofInjective f hf
  let _ : Fintype (Set.range f) := Fintype.ofEquiv (Fin n) e
  have hc : Fintype.card (Set.range f) = n := by
    simpa using (Fintype.card_congr e).symm
  let o := (Fintype.orderIsoFinOfCardEq (Set.range f) hc).symm
  refine ⟨e.trans o.toEquiv, ?_⟩
  intro i j
  change o (e i) < o (e j) ↔ _
  exact o.lt_iff_lt

end Shellsort
