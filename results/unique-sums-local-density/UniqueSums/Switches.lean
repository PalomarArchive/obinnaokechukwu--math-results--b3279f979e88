module

public import UniqueSums.BalancedPositions

@[expose] public section

/-! # Ranks and switch positions in a balanced binary schedule.
The last free bit below a block exists whenever its free-bit rank is positive;
a uniform discrepancy bound controls the distance to that switch. -/
namespace UniqueSums
open scoped BigOperators Classical

def freeBelow {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun j => o j=i

theorem freeCount_mono {r : ℕ} (o : ℕ→Fin r) (i : Fin r) : Monotone (freeCount o i) := by
  intro n m h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem freeCount_le {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (n : ℕ) : freeCount o i n ≤ n := by
  simpa [freeCount] using Finset.card_le_card (Finset.filter_subset (fun j => o j=i) (Finset.range n))

theorem complement_mono {r : ℕ} (o : ℕ→Fin r) (i : Fin r) :
    Monotone fun n => n-freeCount o i n := by
  apply monotone_nat_of_le_succ; intro n
  rw [freeCount_succ]; split <;> omega

theorem free_strict {r : ℕ} (o : ℕ→Fin r) {i : Fin r} {p q : ℕ} (hp : o p=i) (hpq : p<q) :
    freeCount o i p < freeCount o i q := by
  have h := freeCount_mono o i (show p+1≤q by omega)
  rw [freeCount_succ,ite_eq_left hp] at h; omega

def switchBit {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (t : ℕ) : ℕ :=
  if h : (freeBelow o i t).Nonempty then (freeBelow o i t).max' h else 0

theorem switch_exact {r : ℕ} (o : ℕ→Fin r) (i : Fin r) {t : ℕ} (h : 0<freeCount o i t) :
    let p:=switchBit o i t
    p<t ∧ o p=i ∧ freeCount o i t=freeCount o i p+1 := by
  have he : (freeBelow o i t).Nonempty := Finset.card_pos.mp h
  let p:=switchBit o i t
  have hp : p ∈ freeBelow o i t := by simpa [p,switchBit,he] using (freeBelow o i t).max'_mem he
  have hp' := Finset.mem_filter.mp hp
  have hm (j) (hj : j ∈ freeBelow o i t) : j ≤ p := by
    simpa [p,switchBit,he] using (freeBelow o i t).le_max' j hj
  have htt : freeBelow o i t=freeBelow o i (p+1) := by
    ext j; constructor
    · intro hj; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hm j hj; omega),
          (Finset.mem_filter.mp hj).2⟩
    · intro hj; obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hp'.1; omega),hj⟩
  change p<t ∧ o p=i ∧ _
  refine ⟨Finset.mem_range.mp hp'.1,hp'.2,?_⟩
  have hh : freeCount o i t=freeCount o i (p+1) := congrArg Finset.card htt
  simpa only [freeCount_succ,ite_eq_left hp'.2] using hh

theorem switch_mono {r : ℕ} (o : ℕ→Fin r) (i : Fin r) {t u : ℕ} (h : t≤u) :
    switchBit o i t ≤ switchBit o i u := by
  by_cases he : (freeBelow o i t).Nonempty
  · have hs : freeBelow o i t ⊆ freeBelow o i u := Finset.filter_subset_filter _ (Finset.range_mono h)
    have he' := he.mono hs
    simpa [switchBit,he,he'] using (freeBelow o i u).le_max' _ (hs ((freeBelow o i t).max'_mem he))
  · simp [switchBit,he]

theorem switch_distance {r : ℕ} (o : ℕ→Fin r) (i : Fin r) {α R : ℝ} (ha : 0<α)
    (hb : ∀ n, |(freeCount o i n:ℝ)-α*n|≤R) :
    ∃ G : ℕ, ∀ t, 0<freeCount o i t → t ≤ switchBit o i t+G := by
  obtain ⟨G,hG⟩ := exists_nat_gt (2*R/α)
  refine ⟨G,?_⟩
  intro t ht
  let p := switchBit o i t
  obtain ⟨hp,hoi,he⟩ := switch_exact o i ht
  have h1 := (abs_le.mp (hb t)).1
  have h2 := (abs_le.mp (hb p)).2
  have h3 : (freeCount o i t:ℝ)=freeCount o i p+1 := by exact_mod_cast he
  have h4 := (div_lt_iff₀ ha).mp hG
  by_contra! h
  have h5 : (p:ℝ)+G+1 ≤ t := by exact_mod_cast (show p+G+1≤t by omega)
  -- Use the error at p+1, not p, to avoid an extraneous factor 1/α.
  have h6 := (abs_le.mp (hb (p+1))).2
  rw [freeCount_succ,ite_eq_left hoi] at h6
  push_cast at h6
  nlinarith [mul_le_mul_of_nonneg_left h5 ha.le]

end UniqueSums
