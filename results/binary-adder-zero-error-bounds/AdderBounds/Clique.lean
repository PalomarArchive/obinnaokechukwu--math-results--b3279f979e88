module

public import AdderBounds.GraphCodes

@[expose] public section

/-! # Canonical edges and cut forests for §8.4
A tree has one fewer edge than vertices and no nontrivial two-colouring constant on its edges.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {V : Type} [LinearOrder V]
abbrev Label (V : Type) [LinearOrder V] := {p : V × V // p.1 < p.2}
def arrow (e : Label V) : Edge V := ⟨e.val.1,e.val.2⟩
def Ends (e : Label V) (x y : V) := e.val = (x,y) ∨ e.val = (y,x)
def Touch (e : Label V) (x : V) := e.val.1 = x ∨ e.val.2 = x
open scoped Classical in
def deg (F : Finset (Label V)) (x : V) := (F.filter (fun e => Touch e x)).card
structure Forest (S : Finset V) (F : Finset (Label V)) : Prop where
  inside : ∀ e ∈ F, e.val.1 ∈ S ∧ e.val.2 ∈ S
  cut : ∀ e ∈ F, ∃ f : V → Bool, ∀ a ∈ F, f a.val.1 ≠ f a.val.2 ↔ a=e
structure Tree (S : Finset V) (F : Finset (Label V)) : Prop extends Forest S F where
  size : F.card+1=S.card
  mono : ∀ f : V → Bool, (∀ e ∈ F, f e.val.1=f e.val.2) → ∀ x ∈ S, ∀ y ∈ S, f x=f y
variable {S : Finset V} {F : Finset (Label V)} {e : Label V} {x y : V}

theorem edge_exists (h : x ≠ y) : ∃ e, Ends e x y := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨(x,y),h⟩,Or.inl rfl⟩
  · exact ⟨⟨(y,x),h⟩,Or.inr rfl⟩

theorem Ends.touch (he : Ends e x y) (z : V) : Touch e z ↔ x=z ∨ y=z := by
  unfold Touch;rcases he with h|h <;> simp only [h]; tauto

theorem Ends.color (he : Ends e x y) (f : V → Bool) : f e.val.1 = f e.val.2 ↔ f x = f y := by
  rcases he with h|h
  · rw [h]
  · rw [h];exact eq_comm

theorem Forest.cover (h : Forest S F) (he : e ∈ F) (ht : Touch e x) : x ∈ S := by
  rcases ht with h'|h' <;> subst x
  · exact (h.inside _ he).1
  · exact (h.inside _ he).2

theorem Forest.fresh (h : Forest S F) (hx : x ∉ S) (he : Ends e x y) : e ∉ F :=
  fun hmem => hx (h.cover hmem ((he.touch _).mpr (Or.inl rfl)))

theorem Forest.absent (h : Forest S F) (hx : x ∉ S) : deg F x=0 := by
  classical
  unfold deg
  rw [filter_eq_empty_iff.mpr (fun _ hm ht => hx (h.cover hm ht)),card_empty]

omit [LinearOrder V] in
private theorem same {r : V → V → Prop} (f : V → Bool) (h : ∀ x y, r x y → f x=f y)
    (hr : Relation.EqvGen r x y) : f x=f y := by
  induction hr with
  | rel _ _ he => exact h _ _ he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem acyclic (h : Forest S F) : Acyclic arrow F := by
  intro e he hr
  obtain ⟨f,hf⟩ := h.cut _ he
  apply (hf _ he).mpr rfl
  refine same f ?_ hr
  rintro _ _ ⟨a,ha,rfl,rfl⟩
  exact not_ne_iff.mp (mt (hf _ (mem_erase.mp ha).2).mp (mem_erase.mp ha).1)

theorem singleton (x : V) : Tree {x} ∅ := by
  refine ⟨⟨by simp,by simp⟩,by simp,?_⟩
  simp

theorem attach (h : Tree S F) (hx : x ∉ S) (hy : y ∈ S) (he : Ends e x y) :
    Tree (insert x S) (insert e F) := by
  have hn := h.fresh hx he
  have ne : y ≠ x := fun k => hx (k ▸ hy)
  have out (z : V) (hz : z ∈ S) : z ≠ x := fun k => hx (k ▸ hz)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rcases he with he|he <;> simp [he,hy]
    · exact ⟨mem_insert_of_mem (h.inside _ ha).1,mem_insert_of_mem (h.inside _ ha).2⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha₀
    · refine ⟨fun z => decide (z=x),?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · rw [ne_eq,he.color (fun z => decide (z=x))];simp [ne]
      · have hne : b ≠ a := fun k => hn (k ▸ hb)
        simp [out _ (h.inside b hb).1,out _ (h.inside b hb).2,hne]
    · obtain ⟨f,hf⟩ := h.cut _ ha₀
      refine ⟨Function.update f x (f y),?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · have hne : b ≠ a := fun k => hn (k.symm ▸ ha₀)
        rw [ne_eq,he.color];simp [Function.update_of_ne ne,hne]
      · rw [Function.update_of_ne (out _ (h.inside b hb).1),
          Function.update_of_ne (out _ (h.inside b hb).2),hf b hb]
  · rw [card_insert_of_notMem hx,card_insert_of_notMem hn,h.size]
  · intro f hf
    have eq (z : V) (hz : z ∈ insert x S) : f z=f y := by
      rcases mem_insert.mp hz with rfl|hz
      · exact (he.color _).mp (hf _ (mem_insert_self _ _))
      · exact h.mono f (fun b hb => hf b (mem_insert_of_mem hb)) _ hz _ hy
    exact fun z hz w hw => (eq z hz).trans (eq w hw).symm

theorem degree_attach (h : Forest S F) (hx : x ∉ S) (_hy : y ∈ S) (he : Ends e x y) :
    deg (insert e F) x = 1 ∧ ∀ v ∈ S, deg (insert e F) v = deg F v + if y=v then 1 else 0 := by
  classical
  have hn := h.fresh hx he
  have calcdeg (v : V) : deg (insert e F) v = deg F v + if x=v ∨ y=v then 1 else 0 := by
    have hf : e ∉ F.filter (fun a => Touch a v) := fun he => hn (mem_filter.mp he).1
    unfold deg
    rw [filter_insert]
    by_cases ht : Touch e v
    · rw [ite_eq_left ht,card_insert_of_notMem hf,ite_eq_left ((he.touch _).mp ht)]
    · rw [ite_eq_right ht,ite_eq_right (mt (he.touch _).mpr ht),add_zero]
  refine ⟨by simp [calcdeg,h.absent hx],?_⟩
  intro v hv
  have hn' : x ≠ v := fun he => hx (he.symm ▸ hv)
  simp [calcdeg,hn']
end AdderBounds.Graph.Clique
