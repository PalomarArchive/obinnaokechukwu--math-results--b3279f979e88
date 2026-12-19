module

public import PositiveSquareEnergy.CutInterior

@[expose] public section

/-! # Actual realizations of the two sides of a cut

The retained side H keeps all original attachment indices in its groups.
The separated side B has the same groups over U and only the root at u.
-/

namespace PositiveSquareEnergy.Realization

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (R : Realization G)
    {u : V} {U : Finset V}

section Retained

variable [Fintype V]

/-- Retain every group outside U, including the original attachment at the shared vertex. -/
def cutRetained (U : Finset V) : Realization (G.induce (↑(univ \ U) : Set V)) :=
  R.inducedSubrealization _ (⟨Subtype.val, Subtype.val_injective⟩ : R.CutExterior U ↪ R.Index)
    (fun i => mem_sdiff.mpr ⟨mem_univ _, i.property⟩)
    (fun v => ⟨R.root v.val, by rw [R.group_root]; exact (mem_sdiff.mp v.property).2⟩)
    (fun _ => rfl)

theorem cutRetained_matrix (U : Finset V) :
    (R.cutRetained U).matrix = R.cutExteriorMatrix U := rfl

theorem cutRetained_root (h : CutSide G u U) :
    (R.cutRetained U).root ⟨u, h.mem_exterior⟩ = R.cutRoot h := rfl

theorem cutRetained_base (U : Finset V) :
    (R.cutRetained U).base = R.base.submatrix Subtype.val Subtype.val := by
  unfold cutRetained
  apply inducedSubrealization_base

end Retained

def separatedEmbedding (h : CutSide G u U) : Unit ⊕ R.CutInterior U ↪ R.Index :=
  let e : Unit ↪ R.CutExterior U := ⟨fun _ => R.cutRoot h, fun _ _ _ => Subsingleton.elim _ _⟩
  (e.sumMap (Function.Embedding.refl _)).trans (R.cutEquiv U).toEmbedding

def separatedRoot (u : V) (U : Finset V) (v : (↑(insert u U) : Set V)) :
    Unit ⊕ R.CutInterior U :=
  if hv : v.val ∈ U then Sum.inr ⟨R.root v.val, by rw [R.group_root]; exact hv⟩
  else Sum.inl ()

/-- Keep all groups in U but only the shared root in its own group. -/
def cutSeparated (h : CutSide G u U) :
    Realization (G.induce (↑(insert u U) : Set V)) :=
  R.inducedSubrealization _ (R.separatedEmbedding h) (by
    rintro (x | i)
    · change R.group (R.root u) ∈ insert u U
      rw [R.group_root]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem i.property) (R.separatedRoot u U) (by
      intro v
      unfold separatedRoot
      split
      · rfl
      · next hv =>
        have he : v.val = u := (mem_insert.mp v.property).resolve_right hv
        exact congrArg R.root he.symm)

/-- The single zero entry is the shared root with no attached interior. -/
theorem cutSeparated_matrix (h : CutSide G u U) :
    (R.cutSeparated h).matrix =
      joinedMatrix (0 : Matrix Unit Unit ℂ) () (R.cutInteriorMatrix U) (R.cutColumn u U) := by
  ext (x | i) (y | j)
  · exact R.zero_diag _
  · cases x
    change R.matrix (R.root u) j.val = star (R.matrix j.val (R.root u))
    exact (R.hermitian.apply _ _).symm
  · cases y
    rfl
  · rfl

theorem cutSeparated_root (h : CutSide G u U) :
    (R.cutSeparated h).root ⟨u, mem_insert_self _ _⟩ = (Sum.inl () : Unit ⊕ R.CutInterior U) := by
  change R.separatedRoot u U ⟨u, _⟩ = _
  simp [separatedRoot, h.notMem]

theorem cutSeparated_base (h : CutSide G u U) :
    (R.cutSeparated h).base = R.base.submatrix Subtype.val Subtype.val := by
  unfold cutSeparated
  apply inducedSubrealization_base

theorem cutSeparated_interior_empty (h : CutSide G u U) :
    IsEmpty ((R.cutSeparated h).Interior ⟨u, mem_insert_self _ _⟩) := by
  constructor
  rintro ⟨(x | i), he, hn⟩
  · exact hn (R.cutSeparated_root h).symm
  · have hu : R.group i.val = u := congrArg Subtype.val he
    exact h.notMem (hu ▸ i.property)

end PositiveSquareEnergy.Realization
