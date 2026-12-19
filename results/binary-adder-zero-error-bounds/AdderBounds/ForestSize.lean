module

public import AdderBounds.Extension

@[expose] public section

/-! # Size of a forest and the tree leaf criterion -/
open Finset Relation
namespace AdderBounds.Graph
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Allow isolated vertices; contract one edge and forget the old tail. -/
theorem Acyclic.size {d : E → Edge V} {S : Finset E} (h : Acyclic d S) (W : Finset V)
    (hn : W.Nonempty) (hc : ∀ i ∈ S, (d i).tail ∈ W ∧ (d i).head ∈ W) : S.card < W.card := by
  induction S using strongInductionOn generalizing d W with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simpa using card_pos.mpr hn
    have hne : (d i).head ≠ (d i).tail := by
      intro he
      apply h i hi
      rw [he]
      exact .refl _
    obtain ⟨ht,hh⟩ := hc i hi
    have hh' := mem_erase.mpr ⟨hne,hh⟩
    have hr (v : V) (hv : v ∈ W) : rename (d i) v ∈ W.erase (d i).tail := by
      unfold rename
      split
      · exact hh'
      · exact mem_erase.mpr ⟨by assumption,hv⟩
    have hsize := ih _ (erase_ssubset hi) (contract_acyclic h hi)
      (W.erase (d i).tail) ⟨_,hh'⟩ (fun j hj => by
        obtain ⟨hx,hy⟩ := hc j (mem_of_mem_erase hj)
        exact ⟨hr _ hx, hr _ hy⟩)
    have := card_erase_add_one hi
    have := card_erase_add_one ht
    omega

namespace Config
variable {a b : E → V} {S T : Finset E} {π : Equiv.Perm E}

omit [DecidableEq V] in
theorem cuts_iff : Cuts a b S π ↔ Acyclic (graph a b π) S := by
  refine ⟨Cuts.acyclic, ?_⟩
  intro h i hi
  classical
  let r := link (graph a b π) (S.erase i)
  let p := EqvGen r (Sum.inl (a i))
  refine ⟨fun u => decide (p (Sum.inl u)), fun v => decide (p (Sum.inr v)), ?_⟩
  intro e he
  by_cases heq : e = i
  · subst e
    have hp : p (.inl (a i)) := .refl _
    have hn : ¬ p (.inr (b (π i))) := h i hi
    simp [hp,hn]
  · have hxy : EqvGen r (.inl (a e)) (.inr (b (π e))) :=
      .rel _ _ ⟨e, mem_erase.mpr ⟨heq,he⟩,rfl,rfl⟩
    have hp : p (.inl (a e)) ↔ p (.inr (b (π e))) :=
      ⟨fun he' => .trans _ _ _ he' hxy, fun he' => .trans _ _ _ he' (.symm _ _ hxy)⟩
    simp [heq, hp]

private lemma Fits.bound (h : Fits a b S T π) (hs : 0 < S.card) :
    S.card < (S.image a).card + (T.image b).card := by
  have hc (i) (hi : i ∈ S) :
      (graph a b π i).tail ∈ (S.image a).disjSum (T.image b) ∧
      (graph a b π i).head ∈ (S.image a).disjSum (T.image b) :=
    ⟨inl_mem_disjSum.mpr (mem_image_of_mem _ hi),
     inr_mem_disjSum.mpr (mem_image_of_mem _ (show π i ∈ T by rw [← h.1]; exact mem_image_of_mem _ hi))⟩
  obtain ⟨i,hi⟩ := card_pos.mp hs
  rw [← card_disjSum]
  exact h.2.acyclic.size _ ⟨_,(hc i hi).1⟩ hc

theorem Fits.neighbour (h : Fits a b S T π) (hm : 1 < S.card)
    (hs : S.card+1 = (S.image a).card + (T.image b).card)
    {i : E} (hi : i ∈ S) (hl : degree a S (a i) = 1) :
    2 ≤ degree b T (b (π i)) := by
  have hj : π i ∈ T := by rw [← h.1]; exact mem_image_of_mem _ hi
  have hj' := (used_iff b T _).mp (mem_image_of_mem b hj)
  by_contra hn
  have h₁ := (marks_erase_leaf hi hl).2.1
  have h₂ := (marks_erase_leaf (a:=b) hj (by omega)).2.1
  have := card_erase_add_one hi
  have h₃ := (h.erase (i:=i)).bound (by omega)
  have := card_pos.mpr ⟨_,mem_image_of_mem a hi⟩
  have := card_pos.mpr ⟨_,mem_image_of_mem b hj⟩
  omega

end Config
end AdderBounds.Graph
