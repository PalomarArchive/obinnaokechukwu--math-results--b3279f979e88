module

public import AdderBounds.Forest
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Labelled bipartite configurations via separating cuts
An end on each shore is indexed by E. The two copies of the vertex
type V stay disjoint. The matching is a full permutation of the ends.
-/
noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph
namespace Config
variable {E V : Type}

def graph (a b : E → V) (π : Equiv.Perm E) (i : E) : Edge (V ⊕ V) :=
  ⟨.inl (a i), .inr (b (π i))⟩

def Cuts (a b : E → V) (S : Finset E) (π : Equiv.Perm E) : Prop :=
  ∀ i ∈ S, ∃ f g : V → Bool, ∀ e ∈ S, (f (a e) ≠ g (b (π e)) ↔ e = i)

variable [DecidableEq E]
def Fits (a b : E → V) (S T : Finset E) (π : Equiv.Perm E) : Prop :=
  S.image π = T ∧ Cuts a b S π

def matchesOn [Fintype E] (a b : E → V) (S T : Finset E) :=
  univ.filter (Fits a b S T)

variable {a b : E → V} {S T : Finset E} {π : Equiv.Perm E}

omit [DecidableEq E] in
private lemma separate {W : Type} {r : W → W → Prop} (c : W → Bool)
    (hc : ∀ x y, r x y → c x = c y) {x y : W} (h : Relation.EqvGen r x y) :
    c x = c y := by
  induction h with
  | rel x y hxy => exact hc _ _ hxy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Cuts.acyclic (h : Cuts a b S π) : Acyclic (graph a b π) S := by
  intro i hi hr
  obtain ⟨f,g,hfg⟩ := h i hi
  apply (hfg i hi).mpr rfl
  refine separate (Sum.elim f g) ?_ hr
  rintro _ _ ⟨e,he,rfl,rfl⟩
  exact not_ne_iff.mp (mt (hfg e (mem_erase.mp he).2).mp (mem_erase.mp he).1)

theorem Fits.mirror (h : Fits a b S T π) : Fits b a T S π.symm := by
  rcases h with ⟨rfl,h⟩
  constructor
  · simp [image_image, Function.comp_def]
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨f,g,hfg⟩ := h e he
    refine ⟨g,f,?_⟩
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, ne_comm]
    exact hfg k hk

theorem Fits.agree (h : Fits a b S T π) {σ : Equiv.Perm E} (he : ∀ e ∈ S, σ e = π e) :
    Fits a b S T σ := by
  refine ⟨(image_congr he).trans h.1, ?_⟩
  intro i hi
  obtain ⟨f,g,hfg⟩ := h.2 i hi
  exact ⟨f,g,fun e he' => by rw [he e he']; exact hfg e he'⟩

theorem Fits.attach [DecidableEq V] (h : Fits a b S T π) {i : E} (hi : a i ∉ S.image a) :
    Fits a b (insert i S) (insert (π i) T) π := by
  have hn (k : E) (hk : k ∈ S) : a k ≠ a i := fun he => hi (mem_image.mpr ⟨k,hk,he⟩)
  refine ⟨by rw [image_insert, h.1], ?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | hj'
  · refine ⟨fun v => decide (v = a j), fun _ => false, ?_⟩
    intro e he
    rcases mem_insert.mp he with rfl | he'
    · simp
    · have hne : e ≠ j := fun h => hn e he' (congrArg a h)
      simp [hn e he', hne]
  · obtain ⟨f,g,hfg⟩ := h.2 j hj'
    refine ⟨Function.update f (a i) (g (b (π i))), g, ?_⟩
    intro e he
    rcases mem_insert.mp he with rfl | he'
    · have hne : e ≠ j := fun h => hn j hj' (congrArg a h.symm)
      simp [hne]
    · rw [Function.update_of_ne (hn e he')]
      exact hfg e he'

variable [Fintype E]
private lemma mirror_le (a b : E → V) (S T : Finset E) :
    (matchesOn a b S T).card ≤ (matchesOn b a T S).card := by
  apply card_le_card_of_injOn (fun π => π.symm)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.mirror⟩
  · intro π _ σ _ he
    have hh := congrArg (fun ρ : Equiv.Perm E => ρ.symm) he
    exact hh

theorem mirror_count (a b : E → V) (S T : Finset E) :
    (matchesOn a b S T).card = (matchesOn b a T S).card :=
  Nat.le_antisymm (mirror_le a b S T) (mirror_le b a T S)

end Config
end AdderBounds.Graph
