module

public import PositiveSquareEnergy.BridgeDeterminant
public import PositiveSquareEnergy.CycleSplitData

@[expose] public section

/-!
# Ordinary graph determinants across a bridge

Partition the original vertex set into the two given sides and
interpret each cofactor on the actual induced erasure graph.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphPhaseDet_comap_equiv [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : W ≃ V) (t : ℝ) :
    graphPhaseDet G t = graphPhaseDet (G.comap e) t := by
  rw [graphPhaseDet, graphPhaseDet, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [phaseMatrix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rfl

theorem eraseMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    eraseMatrix (G.adjMatrix ℂ) a = (G.induce (↑(univ.erase a) : Set V)).adjMatrix ℂ := by
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem isAcyclic_induce_erase {L : Finset V} (a : L)
    (ha : (G.induce (↑(L.erase a.val) : Set V)).IsAcyclic) :
    ((G.induce (L : Set V)).induce (↑(univ.erase a) : Set L)).IsAcyclic := by
  let f : ((G.induce (L : Set V)).induce (↑(univ.erase a) : Set L)) →g
      G.induce (↑(L.erase a.val) : Set V) :=
    ⟨fun i => ⟨i.val.val, mem_erase.mpr ⟨fun hi =>
      (mem_erase.mp i.prop).1 (Subtype.ext hi), i.val.prop⟩⟩, fun hij => hij⟩
  have hf : Function.Injective f :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(L.erase a.val) => z.val) he))
  intro x p hp
  exact ha (p.map f) (hp.map hf)

theorem CycleBridgeSplit.graphPhaseDet_eq {L R : Finset V} {a b : V}
    (h : CycleBridgeSplit G L R a b) {t : ℝ} (ht : 0 < t) :
    let A := G.induce (L : Set V)
    let B := G.induce (R : Set V)
    let i : L := ⟨a, h.left⟩
    let j : R := ⟨b, h.right⟩
    graphPhaseDet G t = graphPhaseDet A t * graphPhaseDet B t +
      graphPhaseDet (A.induce (↑(univ.erase i) : Set L)) t *
      graphPhaseDet (B.induce (↑(univ.erase j) : Set R)) t := by
  intro A B i j
  let e := partitionEquiv L R h.disjoint h.union
  have hc (x : L) (y : R) : (G.comap e).Adj (.inl x) (.inr y) ↔ x = i ∧ y = j := by
    constructor
    · intro hxy
      obtain ⟨hx, hy⟩ := h.cross _ x.prop _ y.prop hxy
      exact ⟨Subtype.ext hx, Subtype.ext hy⟩
    · rintro ⟨rfl, rfl⟩
      exact h.adj
  have he := adjMatrix_eq_joinedMatrix (G.comap e) A i B j (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) hc
  rw [graphPhaseDet_comap_equiv G e, graphPhaseDet, he,
    det_phaseMatrix_bridge _ _ _ (B.isHermitian_adjMatrix ℂ) _ ht,
    eraseMatrix_adjMatrix, eraseMatrix_adjMatrix]
  rfl

end PositiveSquareEnergy
