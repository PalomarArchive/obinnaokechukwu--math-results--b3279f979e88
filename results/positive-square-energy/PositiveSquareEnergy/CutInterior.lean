module

public import PositiveSquareEnergy.CutSide
public import PositiveSquareEnergy.CopyIncrement
public import PositiveSquareEnergy.Bipartite

@[expose] public section

/-! # The two blocks of a realization at a cut

The exterior includes the entire group at the shared root. The complementary
interior contains every group over U and meets the exterior only at the root
column of the original realization, as required in `lem:copies`.
-/

namespace PositiveSquareEnergy.Realization

universe w

variable {V : Type w} {G : SimpleGraph V} (R : Realization G)

section Induced

variable (S : Set V) {I : Type w} [Fintype I] [DecidableEq I]
    (e : I ↪ R.Index) (hg : ∀ i, R.group (e i) ∈ S)
    (r : S → I) (hr : ∀ v, e (r v) = R.root v.val)

/-- Restrict to embedded indices over an induced base, retaining all its roots. -/
def inducedSubrealization : Realization (G.induce S) where
  Index := I
  group i := ⟨R.group (e i), hg i⟩
  root := r
  group_root v := Subtype.ext ((congrArg R.group (hr v)).trans (R.group_root _))
  matrix := R.matrix.submatrix e e
  hermitian := R.hermitian.submatrix e
  zero_diag i := R.zero_diag (e i)
  support := by
    intro u v
    rw [SimpleGraph.induce_adj, R.support]
    simp only [Matrix.submatrix_apply, hr]
    exact and_congr (not_congr Subtype.val_inj) Iff.rfl
  edgeBound := by
    intro u v ha
    simp only [Matrix.submatrix_apply, hr]
    exact R.edgeBound u.val v.val ha
  triangleCondition := by
    intro u v w huv hvw hwu
    simp only [Matrix.submatrix_apply, hr]
    exact R.triangleCondition u.val v.val w.val huv hvw hwu
  cross := by
    intro i j hne hn
    have hd : R.group (e i) ≠ R.group (e j) := fun he => hne (Subtype.ext he)
    obtain ⟨hi, hj⟩ := R.cross (e i) (e j) hd hn
    exact ⟨e.injective (hi.trans (hr ⟨_, hg i⟩).symm),
      e.injective (hj.trans (hr ⟨_, hg j⟩).symm)⟩
  bipartite := by
    obtain ⟨c⟩ := R.bipartite
    refine ⟨⟨fun i => c (e i), ?_⟩⟩
    rintro i j ⟨hne, ⟨he, hn⟩ | ⟨he, hn⟩⟩
    · exact c.valid ⟨fun h => hne (e.injective h), Or.inl ⟨congrArg Subtype.val he, hn⟩⟩
    · exact c.valid ⟨fun h => hne (e.injective h), Or.inr ⟨congrArg Subtype.val he, hn⟩⟩

theorem inducedSubrealization_base :
    (R.inducedSubrealization S e hg r hr).base = R.base.submatrix Subtype.val Subtype.val := by
  ext i j
  change R.matrix (e (r i)) (e (r j)) = R.matrix (R.root i.val) (R.root j.val)
  rw [hr, hr]

end Induced

abbrev CutExterior (U : Finset V) := {i : R.Index // R.group i ∉ U}

abbrev CutInterior (U : Finset V) := {i : R.Index // R.group i ∈ U}

variable {u : V} {U : Finset V}

def cutRoot (h : CutSide G u U) : R.CutExterior U :=
  ⟨R.root u, by rw [R.group_root]; exact h.notMem⟩

def cutExteriorMatrix (U : Finset V) : Matrix (R.CutExterior U) (R.CutExterior U) ℂ :=
  R.matrix.submatrix Subtype.val Subtype.val

def cutInteriorMatrix (U : Finset V) : Matrix (R.CutInterior U) (R.CutInterior U) ℂ :=
  R.matrix.submatrix Subtype.val Subtype.val

def cutColumn (u : V) (U : Finset V) (i : R.CutInterior U) : ℂ :=
  R.matrix i.val (R.root u)

theorem cutExteriorMatrix_hermitian (U : Finset V) : (R.cutExteriorMatrix U).IsHermitian :=
  R.hermitian.submatrix Subtype.val

theorem cutInteriorMatrix_hermitian (U : Finset V) : (R.cutInteriorMatrix U).IsHermitian :=
  R.hermitian.submatrix Subtype.val

theorem cutExteriorMatrix_root (h : CutSide G u U) :
    R.cutExteriorMatrix U (R.cutRoot h) (R.cutRoot h) = 0 :=
  R.zero_diag _

private theorem cutColumn_block (h : CutSide G u U) (i : R.CutInterior U) (j : R.CutExterior U) :
    R.matrix i.val j.val = rootColumn (R.cutRoot h) (R.cutColumn u U) i j := by
  by_cases he : R.cutRoot h = j
  · subst j
    simp [rootColumn, cutColumn, cutRoot]
  rw [rootColumn, Matrix.of_apply, ite_eq_right he]
  by_contra hn
  have hd : R.group i.val ≠ R.group j.val := fun eq => j.property (eq ▸ i.property)
  obtain ⟨hi, hj⟩ := R.cross i.val j.val hd hn
  have ha : G.Adj (R.group i.val) (R.group j.val) := by
    refine (R.support _ _).mpr ⟨hd, ?_⟩
    change R.matrix (R.root (R.group i.val)) (R.root (R.group j.val)) ≠ 0
    rwa [← hi, ← hj]
  have hu := (h.closed _ i.property _ ha).resolve_left j.property
  exact he (Subtype.ext ((congrArg R.root hu.symm).trans hj.symm))

variable [DecidableEq V]

def cutEquiv (U : Finset V) : R.CutExterior U ⊕ R.CutInterior U ≃ R.Index :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl fun i : R.Index => R.group i ∈ U)

/-- In the reordered matrix the entire coupling is through the original root at u. -/
theorem matrix_cutBlocks (h : CutSide G u U) :
    R.matrix.submatrix (R.cutEquiv U) (R.cutEquiv U) =
      joinedMatrix (R.cutExteriorMatrix U) (R.cutRoot h) (R.cutInteriorMatrix U)
        (R.cutColumn u U) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · change R.matrix i.val j.val = star (rootColumn (R.cutRoot h) (R.cutColumn u U) j i)
    rw [← R.cutColumn_block h, R.hermitian.apply]
  · exact R.cutColumn_block h i j
  · rfl

/-- Align every retained attachment coloring to the given interior bipartition. -/
theorem cutInterior_coloring (U : Finset V) (hb : (G.induce (U : Set V)).IsBipartite) :
    ∃ c : R.CutInterior U → Fin 2, ∀ i j, R.cutInteriorMatrix U i j ≠ 0 → c i ≠ c j := by
  let e : R.CutInterior U ↪ R.Index := ⟨Subtype.val, Subtype.val_injective⟩
  let r (v : (U : Set V)) : R.CutInterior U := ⟨R.root v.val, by rw [R.group_root]; exact v.property⟩
  exact (R.inducedSubrealization (U : Set V) e (fun i => i.property) r
    (fun _ => rfl)).exists_coloring_of_isBipartite hb

end PositiveSquareEnergy.Realization
