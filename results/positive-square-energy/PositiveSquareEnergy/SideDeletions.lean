module

public import PositiveSquareEnergy.CutSelection

@[expose] public section

/-!
# No cut vertex inside the selected side

Deleting the common root leaves the connected interior. For every other
deletion a walk towards the root stays on this side until it reaches the
root, as in the rank-two paragraph of `lem:nocut`.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

theorem SmallCutSide.deletionsConnected
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {U : Finset V} (h : SmallCutSide G u U) :
    DeletionsConnected (G.induce (↑(insert u U) : Set V)) := by
  let S := insert u U
  let B := G.induce (S : Set V)
  intro v
  let T := (univ.erase v : Finset (S : Set V))
  let D := B.induce (T : Set (S : Set V))
  have memT {x : V} (hx : x ∈ S) (hne : x ≠ v.val) :
      (⟨x, hx⟩ : (S : Set V)) ∈ T :=
    mem_erase.mpr ⟨fun e => hne (congrArg Subtype.val e), mem_univ _⟩
  by_cases hv : v.val = u
  · let f : G.induce (U : Set V) →g D :=
      ⟨fun x => ⟨⟨x.val, mem_insert_of_mem x.property⟩,
        memT _ (fun e => h.notMem ((e.trans hv) ▸ x.property))⟩,
        fun hxy => hxy⟩
    have hsurj : Function.Surjective f := by
      intro x
      have hne : x.val.val ≠ u := fun e =>
        (mem_erase.mp x.property).1 (Subtype.ext (e.trans hv.symm))
      have hx : x.val.val ∈ U := (mem_insert.mp x.val.property).resolve_left hne
      exact ⟨⟨x.val.val, hx⟩, rfl⟩
    exact h.connected.map f hsurj
  · have hvU : v.val ∈ U := (mem_insert.mp v.property).resolve_left hv
    let A := univ.erase v.val
    let r : (T : Set (S : Set V)) :=
      ⟨⟨u, mem_insert_self _ _⟩, memT _ (Ne.symm hv)⟩
    let lift (x : (A : Set V)) (hx : x.val ∈ S) : (T : Set (S : Set V)) :=
      ⟨⟨x.val, hx⟩, memT hx (mem_erase.mp x.property).1⟩
    have walk {x y : (A : Set V)} (p : (G.induce (A : Set V)).Walk x y)
        (hx : x.val ∈ S) (hy : y.val = u) : D.Reachable (lift x hx) r := by
      induction p with
      | nil =>
        have he : lift _ hx = r := Subtype.ext (Subtype.ext hy)
        rw [he]
      | @cons x y z hxy _ ih =>
        rcases mem_insert.mp hx with hx' | hx'
        · have he : lift x hx = r := Subtype.ext (Subtype.ext hx')
          rw [he]
        · have hnext : y.val ∈ S := mem_insert.mpr (h.closed _ hx' _ hxy).symm
          have hadj : D.Adj (lift x hx) (lift y hnext) := hxy
          exact hadj.reachable.trans (ih hnext hy)
    refine (connected_iff_exists_forall_reachable D).mpr ⟨r, ?_⟩
    intro w
    have hw : w.val.val ≠ v.val := fun e => (mem_erase.mp w.property).1 (Subtype.ext e)
    let x : (A : Set V) := ⟨w.val.val, mem_erase.mpr ⟨hw, mem_univ _⟩⟩
    let y : (A : Set V) := ⟨u, mem_erase.mpr ⟨Ne.symm hv, mem_univ _⟩⟩
    obtain ⟨p⟩ := h.deletions v.val hvU x y
    exact (walk p w.val.property rfl).symm

end PositiveSquareEnergy
