module

public import AdderBounds.EndWeights

@[expose] public section

/-! # Pairing a fresh leaf with a prescribed end
A bijection counts completions on *all* M labels. It is not a
bijection of partial matchings: the old, spare right end must be kept.
-/
open Finset
open scoped Classical
namespace AdderBounds.Graph.Config
variable {E V : Type} [DecidableEq E]
variable {a b : E → V} {S T : Finset E} {i j : E}
theorem Fits.erase {π : Equiv.Perm E} (h : Fits a b S T π) :
    Fits a b (S.erase i) (T.erase (π i)) π := by
  refine ⟨by rw [image_erase π.injective, h.1], ?_⟩
  intro e he
  obtain ⟨f,g,hfg⟩ := h.2 e (mem_of_mem_erase he)
  exact ⟨f,g,fun k hk => hfg k (mem_of_mem_erase hk)⟩

private lemma spare_swap {π : Equiv.Perm E} {x : E}
    (h : Fits a b (S.erase i) (T.erase j) π) (hx : x ∉ T.erase j) :
    Fits a b (S.erase i) (T.erase j) (π.trans (Equiv.swap x j)) := by
  apply h.agree
  intro e he
  have hpi : π e ∈ T.erase j := h.1 ▸ mem_image_of_mem π he
  exact Equiv.swap_apply_of_ne_of_ne (fun heq => hx (heq ▸ hpi)) (mem_erase.mp hpi).1

theorem extend_count [Fintype E] [DecidableEq V] (hi : i ∈ S) (hj : j ∈ T)
    (hl : a i ∉ (S.erase i).image a) :
    (matchesOn a b (S.erase i) (T.erase j)).card =
    (Fintype.card E - T.card + 1) * ((matchesOn a b S T).filter fun π => π i = j).card := by
  have hsize : (univ \ T.erase j).card = Fintype.card E - T.card + 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_erase_add_one hj
    have := card_le_univ T
    omega
  rw [← hsize, ← card_product]
  refine card_bij' (fun π _ => (π i, π.trans (Equiv.swap (π i) j)))
      (fun p _ => p.2.trans (Equiv.swap p.1 j)) ?_ ?_ ?_ ?_
  · intro π hπ
    have h : Fits a b (S.erase i) (T.erase j) π := (mem_filter.mp hπ).2
    have hn : π i ∉ T.erase j := by
      rw [← h.1]
      exact fun hmem => by
        obtain ⟨k,hk,he⟩ := mem_image.mp hmem
        exact (mem_erase.mp hk).1 (π.injective he)
    have hf := (spare_swap h hn).attach hl
    rw [Equiv.trans_apply, Equiv.swap_apply_left, insert_erase hi, insert_erase hj] at hf
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hn⟩, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, Equiv.swap_apply_left _ _⟩⟩
  · rintro ⟨x,σ⟩ hp
    obtain ⟨hx,hσ⟩ := mem_product.mp hp
    obtain ⟨hh,hj'⟩ := mem_filter.mp hσ
    have hf := Fits.erase (i:=i) (mem_filter.mp hh).2
    rw [hj'] at hf
    exact mem_filter.mpr ⟨mem_univ _, spare_swap hf (mem_sdiff.mp hx).2⟩
  · intro π _
    dsimp
    rw [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
  · rintro ⟨x,σ⟩ hp
    have hj' : σ i = j := (mem_filter.mp (mem_product.mp hp).2).2
    dsimp
    rw [hj', Equiv.swap_apply_right, Equiv.trans_assoc, Equiv.swap_swap,
      Equiv.trans_refl]

end AdderBounds.Graph.Config
