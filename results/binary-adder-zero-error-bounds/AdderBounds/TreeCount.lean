module

public import AdderBounds.ForestSize

@[expose] public section

/-! # Exact tree count on two prescribed sets of ends
Retain the completion to a full permutation throughout the induction.
The factorial shifts come from the occupied vertices on the *leaf* side.
-/
open Finset
open scoped Classical
namespace AdderBounds.Graph.Config
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]

def weight (a : E → V) (S : Finset E) := ((S.image a).card - 1).factorial * marks a S

private lemma base (a b : E → V) (i j : E) :
    (matchesOn a b {i} {j}).card = (Fintype.card E - 1).factorial * weight a {i} * weight b {j} := by
  have h := extend_count (a:=a) (b:=b) (mem_singleton_self i) (mem_singleton_self j) (by simp)
  have hf : ((matchesOn a b {i} {j}).filter fun π => π i = j) = matchesOn a b {i} {j} := by
    apply filter_true_of_mem
    intro π hπ
    simpa using (mem_filter.mp hπ).2.1
  have h₀ : matchesOn a b ∅ ∅ = univ := by ext; simp [matchesOn, Fits, Cuts]
  rw [hf, erase_singleton, erase_singleton, h₀, card_univ, Fintype.card_perm, card_singleton] at h
  have hp := Nat.succ_pos (Fintype.card E - 1)
  have hE : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : (Fintype.card E).factorial =
      (Fintype.card E - 1 + 1) * (Fintype.card E - 1).factorial := by
    rw [← Nat.factorial_succ, Nat.sub_add_cancel hE]
  rw [he] at h
  simpa [weight, marks, degree, ends, filter_singleton] using (Nat.eq_of_mul_eq_mul_left hp h).symm

private lemma weighted_sum (a b : E → V) (S T : Finset E)
    (i : E) (hi : i ∈ S) (hl : degree a S (a i) = 1)
    (hn : 1 < S.card) (hv : S.card + 1 = (S.image a).card + (T.image b).card) :
    (∑ j ∈ T with 2 ≤ degree b T (b j), (matchesOn a b (S.erase i) (T.erase j)).card) =
    (Fintype.card E - T.card + 1) * (matchesOn a b S T).card := by
  have hi' := (marks_erase_leaf hi hl).1
  have hf : ((matchesOn a b S T).filter fun π => π i ∈ T.filter fun j => 2 ≤ degree b T (b j)) =
      matchesOn a b S T := by
    apply filter_true_of_mem
    intro π hπ
    have h : Fits a b S T π := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨by rw [← h.1]; exact mem_image_of_mem _ hi, h.neighbour hn hv hi hl⟩
  conv_rhs => rw [← hf, ← sum_card_fiberwise_eq_card_filter, mul_sum]
  exact sum_congr rfl fun j hj => extend_count hi (mem_filter.mp hj).1 hi'

private lemma leaf_step (a b : E → V) (S T : Finset E) (he : S.card = T.card)
    (hn : 1 < S.card) (hv : S.card+1 = (S.image a).card + (T.image b).card)
    (ha : Leaf a S)
    (ih : ∀ S' T' : Finset E, S'.card < S.card → S'.card = T'.card → 0 < S'.card →
      S'.card+1 = (S'.image a).card + (T'.image b).card →
      (matchesOn a b S' T').card = (Fintype.card E - S'.card).factorial * weight a S' * weight b T') :
    (matchesOn a b S T).card = (Fintype.card E - S.card).factorial * weight a S * weight b T := by
  obtain ⟨hs,i,hi,hl⟩ := ha
  obtain ⟨_,hocc,hw⟩ := marks_erase_leaf hi hl
  have hm := card_le_univ S
  have her := card_erase_add_one hi
  have hf : Fintype.card E - (S.erase i).card = Fintype.card E - S.card + 1 := by omega
  have h' (j) (hj : j ∈ T.filter fun j => 2 ≤ degree b T (b j)) :
      (matchesOn a b (S.erase i) (T.erase j)).card =
      ((Fintype.card E - S.card + 1).factorial * ((S.image a).card - 1 - 1).factorial *
        marks a S * ((T.image b).card - 1).factorial) * marks b (T.erase j) := by
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have := card_erase_add_one hj
    have hb := erase_keeps_owners hj hj'
    rw [ih _ _ (by omega) (by omega) (by omega) (by rw [hb]; omega), hf]
    unfold weight
    rw [hw,hocc,hb]
    ac_rfl
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (Fintype.card E - T.card))
  rw [← weighted_sum a b S T i hi hl hn hv, sum_congr rfl h', ← mul_sum, neighbour_sum,
    show T.card - (T.image b).card = (S.image a).card - 1 - 1 + 1 by omega,
    Nat.factorial_succ]
  unfold weight
  conv_rhs =>
    rw [← he]
    arg 2
    arg 1
    arg 2
    arg 1
    rw [show (S.image a).card - 1 = (S.image a).card - 1 - 1 + 1 by omega, Nat.factorial_succ]
  simp only [Nat.succ_eq_add_one]
  ac_rfl

theorem matches_count (a b : E → V) (S T : Finset E) (he : S.card = T.card)
    (hn : 0 < S.card) (hv : S.card + 1 = (S.image a).card + (T.image b).card) :
    (matchesOn a b S T).card = (Fintype.card E - S.card).factorial * weight a S * weight b T := by
  generalize hs : S.card = n
  induction n using Nat.strong_induction_on generalizing S T a b with
  | h n ih =>
    rw [← hs]
    by_cases hh : S.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hh
      obtain ⟨j,rfl⟩ := card_eq_one.mp (he.symm.trans hh)
      exact base a b i j
    have hm : 1 < S.card := by omega
    rcases leaf_exists a b S T he hm hv with ha | hb
    · apply leaf_step a b S T he hm hv ha
      intro S' T' hl he' hn' hv'
      exact ih _ (hl.trans_eq hs) _ _ _ _ he' hn' hv' rfl
    · rw [mirror_count, he, mul_right_comm]
      apply leaf_step b a T S he.symm (by omega) (by omega) hb
      intro T' S' hl he' hn' hv'
      exact ih _ (by omega) _ _ _ _ he' hn' hv' rfl

end AdderBounds.Graph.Config
