module

public import AdderBounds.FairScore
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Exact avoidance probability and entropy loss -/

noncomputable section
open Finset
namespace AdderBounds.Graph.Config
variable {E : Type} [Fintype E] [DecidableEq E]
def avoid (M r : ℕ) : ℝ := ((M-r).choose r : ℝ) / M.choose r
def overlap (M r : ℕ) : ℝ := H (M-r) r - H M r - bit (M+1)
private lemma target_fibre (G T : Finset E) (h : G.card = T.card) :
    (univ.filter (fun π : Equiv.Perm E => G.image π = T)).card =
    (univ.filter (fun π : Equiv.Perm E => G.image π = G)).card := by
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_map_finset_eq G T h
  rw [map_eq_image] at he
  change G.image σ = T at he
  suffices hf : ∀ π : Equiv.Perm E, G.image π = G → G.image (π.trans σ) = T by
    refine (card_bij' (s:=univ.filter (fun π : Equiv.Perm E => G.image π = G))
      (t:=univ.filter (fun π : Equiv.Perm E => G.image π = T))
      (fun π _ => π.trans σ) (fun π _ => π.trans σ.symm) ?_ ?_ ?_ ?_).symm
    · exact fun π hπ => mem_filter.mpr ⟨mem_univ _, hf _ (mem_filter.mp hπ).2⟩
    · intro π hπ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show ⇑(π.trans σ.symm) = σ.symm ∘ π by rfl, ←image_image,(mem_filter.mp hπ).2,←he]
      simp [image_image]
    · intro π _
      ext; simp
    · intro π _
      ext; simp
  intro π hπ
  rw [show ⇑(π.trans σ) = σ ∘ π by rfl, ←image_image,hπ,he]

private lemma pool_fibre (G A : Finset E) :
    (univ.filter (fun π : Equiv.Perm E => G.image π ⊆ A)).card =
    A.card.choose G.card * (univ.filter (fun π : Equiv.Perm E => G.image π = G)).card := by
  let P := univ.filter (fun π : Equiv.Perm E => G.image π ⊆ A)
  have hs (π : Equiv.Perm E) (h : π ∈ P) : G.image π ∈ A.powersetCard G.card :=
    mem_powersetCard.mpr ⟨(mem_filter.mp h).2,card_image_of_injective _ π.injective⟩
  have he (T) (ht : T ∈ A.powersetCard G.card) :
      (P.filter (fun π : Equiv.Perm E => G.image π = T)).card =
        (univ.filter (fun π : Equiv.Perm E => G.image π = G)).card := by
    have hh := mem_powersetCard.mp ht
    rw [← target_fibre G T hh.2.symm]
    congr 1
    ext π
    simp only [P,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun e => e ▸ hh.1
  have hc := sum_fiberwise_of_maps_to (g:=fun π : Equiv.Perm E => G.image π) hs (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  rw [sum_congr rfl he,sum_const,smul_eq_mul,card_powersetCard] at hc
  exact hc.symm

theorem avoid_exact {F G : Finset E} {r : ℕ} (hF : F.card = r) (hG : G.card = r) :
    (∑ π : Equiv.Perm E, if Disjoint F (G.image π) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm E) = avoid (Fintype.card E) r := by
  have he (π : Equiv.Perm E) : Disjoint F (G.image π) ↔ G.image π ⊆ univ \ F := by
    rw [subset_sdiff,and_iff_right (subset_univ _),disjoint_comm]
  have hall := pool_fibre G univ
  simp only [subset_univ, filter_true,card_univ,hG] at hall
  have hp : 0 < (Fintype.card E).choose r := Nat.choose_pos (hG ▸ card_le_univ G)
  have hp' : 0 < (Fintype.card (Equiv.Perm E):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [he]
  rw [sum_boole,pool_fibre,card_sdiff_of_subset (subset_univ _),card_univ,hG,hF,avoid,
    div_eq_div_iff hp'.ne' (Nat.cast_pos.mpr hp).ne',hall]
  push_cast
  ring

theorem avoid_subsets {F G : Finset E} {s : ℕ} (hF : F.card ≤ s) (hG : G.card ≤ s)
    (hs : s ≤ Fintype.card E) :
    avoid (Fintype.card E) s ≤ (∑ π : Equiv.Perm E, if Disjoint F (G.image π) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm E) := by
  obtain ⟨F',hff,hf⟩ := exists_superset_card_eq hF hs
  obtain ⟨G',hgg,hg⟩ := exists_superset_card_eq hG hs
  rw [← avoid_exact hf hg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro π _
  by_cases hd : Disjoint F' (G'.image π)
  · rw [ite_eq_left hd,ite_eq_left (hd.mono hff (image_subset_image hgg))]
  · rw [ite_eq_right hd]
    split <;> norm_num

theorem avoid_log {M r : ℕ} (h : 2*r ≤ M) :
    0 < avoid M r ∧ overlap M r ≤ Real.logb 2 (avoid M r) := by
  have hr : r ≤ M-r := by omega
  have hm : r ≤ M := by omega
  have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hr)
  have h₂ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hm)
  refine ⟨div_pos h₁ h₂,?_⟩
  rw [avoid,Real.logb_div h₁.ne' h₂.ne',overlap]
  have h₃ := bit_mono (Nat.succ_pos (M-r)) (Nat.succ_le_succ (Nat.sub_le M r))
  change _ ≤ bit _ - bit _
  linarith only [(choose_entropy hr).1,(choose_entropy hm).2,h₃]
end AdderBounds.Graph.Config
