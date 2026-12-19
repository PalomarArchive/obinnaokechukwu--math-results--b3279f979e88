module

public import AdderBounds.Clique

@[expose] public section

/-! # Degrees and edge count of the complete graph
Incidence uses the signed column, so every ordered edge contributes at both endpoints.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {V : Type} [LinearOrder V] [Fintype V]

private lemma touches (e : Label V) (x : V) :
    e ∈ incident arrow univ x ↔ Touch e x := by
  rw [incident,mem_filter]
  by_cases h : x=e.val.1
  · subst x; simp [arrow,column,unitAt,e.property.ne,Touch]
  by_cases g : x=e.val.2
  · subst x; simp [arrow,column,unitAt,h,Touch]
  simp [arrow,column,unitAt,h,g,Touch,Ne.symm h,Ne.symm g]

omit [Fintype V] in
private lemma recover {x : V} {e : Label V} (h : Touch e x) :
    Ends e x (other x (arrow e)) ∧ other x (arrow e) ≠ x := by
  rcases h with h|h <;> subst x <;> simp [Ends,other,arrow,e.property.ne,e.property.ne.symm]

omit [Fintype V] in
private lemma sorted {x y : V} {e f : Label V} (he : Ends e x y) (hf : Ends f x y) :
    e=f := by
  have h := e.property
  have g := f.property
  rcases he with he|he <;> rcases hf with hf|hf <;> try exact Subtype.ext (he.trans hf.symm)
  all_goals
    rw [he] at h
    rw [hf] at g
    exact (lt_asymm h g).elim

theorem regular (x : V) :
    (incident arrow univ x).card = Fintype.card V-1 := by
  rw [←card_univ,←card_erase_of_mem (mem_univ x)]
  refine card_bij (fun e _ => other x (arrow e)) ?_ ?_ ?_
  · intro e h
    exact mem_erase.mpr ⟨(recover ((touches e x).mp h)).2,mem_univ _⟩
  · intro e he f hf h
    have a := (recover ((touches e x).mp he)).1
    rw [h] at a
    exact sorted a (recover ((touches f x).mp hf)).1
  · intro y hy
    have hne := (mem_erase.mp hy).1
    obtain ⟨e,he⟩ := edge_exists hne.symm
    refine ⟨e,(touches e x).mpr ((he.touch x).mpr (Or.inl rfl)),?_⟩
    rcases he with he|he <;> simp [other,arrow,he,hne]

theorem edges (V : Type) [LinearOrder V] [Fintype V] :
    2*Fintype.card (Label V) = Fintype.card V*(Fintype.card V-1) := by
  classical
  have h (e : Label V) : (∑ x : V, if Touch e x then 1 else (0:ℕ)) = 2 := by
    have he : univ.filter (Touch e) = {e.val.1,e.val.2} := by
      ext x; simp [Touch,eq_comm]
    rw [sum_boole,he]; simp [e.property.ne]
  have g (x : V) : (∑ e : Label V, if Touch e x then 1 else (0:ℕ)) = Fintype.card V-1 := by
    have he : univ.filter (fun e => Touch e x) = incident arrow univ x := by
      ext e; simp [touches]
    rw [sum_boole,he,regular];simp
  have hs := sum_comm (s:=univ) (t:=univ) (f:=fun (e:Label V) (x:V) => if Touch e x then 1 else (0:ℕ))
  simpa only [h,g,sum_const,card_univ,smul_eq_mul,mul_comm 2] using hs

end AdderBounds.Graph.Clique
