module

public import AdderBounds.TreeCount
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Choosing marked ends on one shore
First choose one end at each used vertex; then choose all other
selected ends at once. This implements the coefficient extraction
in §7.3, with no generating-function infrastructure.
-/
open Finset
namespace AdderBounds.Graph.Config
variable {L d K r : ℕ}

def selected (L d K r : ℕ) :=
  (powersetCard r (univ : Finset (Fin L × Fin d))).filter fun S => (S.image Prod.fst).card = K

private def pick (A : Finset (Fin L)) (f : ↥A → Fin d) :=
  univ.image (fun v : ↥A => (v.val, f v))

private lemma pick_card (A : Finset (Fin L)) (f : ↥A → Fin d) :
    (pick A f).card = A.card := by
  unfold pick
  rw [card_image_of_injective _ (fun u v h => Subtype.ext (congrArg Prod.fst h)), card_univ,
    Fintype.card_coe]

private lemma on_left (S : Finset (Fin L × Fin d)) (v : Fin L) :
    (univ.filter (fun j : Fin d => (v,j) ∈ S)).card = degree Prod.fst S v := by
  refine card_bij (fun j _ => (v,j)) ?_ ?_ ?_
  · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨w,j⟩ hj
    obtain ⟨h,hv⟩ := mem_filter.mp hj
    change w = v at hv
    subst w
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private lemma mark_count (A : Finset (Fin L)) (S : Finset (Fin L × Fin d))
    (hS : S.image Prod.fst = A) :
    (univ.filter (fun f : ↥A → Fin d => pick A f ⊆ S)).card = marks Prod.fst S := by
  have h : (univ.filter (fun f : ↥A → Fin d => pick A f ⊆ S)) =
      Fintype.piFinset (fun v : ↥A => univ.filter (fun j : Fin d => (v.val,j) ∈ S)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, pick, image_subset_iff,
      forall_const]
  rw [h, Fintype.card_piFinset, marks, hS, ← prod_attach A (degree Prod.fst S), attach_eq_univ]
  exact prod_congr rfl fun (v : ↥A) _ => on_left S v.val

private lemma superset_count (A : Finset (Fin L)) (hA : A.card = K) (hk : K ≤ r)
    (f : ↥A → Fin d) :
    (((selected L d K r).filter fun S => S.image Prod.fst = A).filter
      fun S => pick A f ⊆ S).card = ((d-1)*K).choose (r-K) := by
  have h : (((selected L d K r).filter fun S => S.image Prod.fst = A).filter
      fun S => pick A f ⊆ S) =
      (powersetCard r (A ×ˢ (univ : Finset (Fin d)))).filter fun S => pick A f ⊆ S := by
    ext S
    simp only [selected, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hsize,_⟩,hs⟩,hp⟩
      refine ⟨⟨?_,hsize⟩,hp⟩
      intro x hx
      exact mem_product.mpr ⟨by rw [← hs]; exact mem_image_of_mem _ hx,mem_univ _⟩
    · rintro ⟨⟨hsub,hsize⟩,hp⟩
      have hs : S.image Prod.fst = A := by
        apply Subset.antisymm
        · exact image_subset_iff.mpr fun _ hx => (mem_product.mp (hsub hx)).1
        · intro v hv
          refine mem_image.mpr ⟨(v,f ⟨v,hv⟩),hp ?_,rfl⟩
          exact mem_image_of_mem (fun w : ↥A => (w.val, f w)) (mem_univ ⟨v,hv⟩)
      exact ⟨⟨⟨hsize,hs ▸ hA⟩,hs⟩,hp⟩
  have hsub : pick A f ⊆ A ×ˢ (univ : Finset (Fin d)) :=
    image_subset_iff.mpr fun v _ => mem_product.mpr ⟨v.property,mem_univ _⟩
  rw [h, card_filter_powersetCard_subset _ _ _ hsub (by rw [pick_card,hA]; exact hk),
    card_product, card_univ, Fintype.card_fin, pick_card,hA, Nat.sub_mul, one_mul,
    mul_comm K d]

private lemma count_at (A : Finset (Fin L)) (hA : A.card = K) (hk : K ≤ r) :
    (∑ S ∈ selected L d K r with S.image Prod.fst = A, marks Prod.fst S) =
      d^K * ((d-1)*K).choose (r-K) := by
  let U := (selected L d K r).filter fun S => S.image Prod.fst = A
  calc
    _ = ∑ S ∈ U, ∑ f : ↥A → Fin d, if pick A f ⊆ S then 1 else 0 := by
      refine sum_congr rfl fun S hS => ?_
      rw [← card_filter, mark_count _ _ (mem_filter.mp hS).2]
    _ = _ := by
      rw [sum_comm, sum_const_nat (m:=((d-1)*K).choose (r-K)) (fun f _ => by
        rw [← card_filter]; exact superset_count A hA hk f), card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hA]

theorem selected_marks (hk : K ≤ r) :
    (∑ S ∈ selected L d K r, marks Prod.fst S) =
      L.choose K * (d^K * ((d-1)*K).choose (r-K)) := by
  have hm (S) (h : S ∈ selected L d K r) : S.image Prod.fst ∈ powersetCard K univ :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to hm, sum_const_nat (m:=d^K * ((d-1)*K).choose (r-K))
    (fun A hA => count_at A (mem_powersetCard.mp hA).2 hk), card_powersetCard, card_univ,
    Fintype.card_fin]

end AdderBounds.Graph.Config
