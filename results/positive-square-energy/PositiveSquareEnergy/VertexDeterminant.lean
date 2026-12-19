module

public import PositiveSquareEnergy.GraphBridge

@[expose] public section

/-!
# Schur determinants at a common vertex

The designated vertex appears in both closed sides. Eliminating the
two open interiors leaves the sum of the two root increments, with
just one copy of the original scalar diagonal.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def graphRootIncrement (u : V) (U : Finset V) (t : ℝ) : ℂ :=
  rootIncrement ((G.induce (U : Set V)).adjMatrix ℂ) (fun i => G.adjMatrix ℂ i.val u) t

theorem graphRootIncrement_re_nonneg (u : V) (U : Finset V) {t : ℝ} (ht : 0 < t) :
    0 ≤ (graphRootIncrement G u U t).re := by
  exact rootIncrement_re_nonneg _ ((G.induce (U : Set V)).isHermitian_adjMatrix ℂ) _ ht

private noncomputable def insertIndex {u : V} {U : Finset V} (hu : u ∉ U) :
    Unit ⊕ U ≃ ↥(insert u U) := by
  let f : Unit ⊕ U → ↥(insert u U) :=
    Sum.elim (fun _ => ⟨u, mem_insert_self _ _⟩) (fun i => ⟨i.val, mem_insert_of_mem i.prop⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · have h : u = j.val := congrArg Subtype.val he
      exact (hu (h.symm ▸ j.prop)).elim
    · have h : i.val = u := congrArg Subtype.val he
      exact (hu (h ▸ i.prop)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : ↥(insert u U) => x.val) he))
  · rintro ⟨v, hv⟩
    rcases mem_insert.mp hv with rfl | hv'
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr ⟨v, hv'⟩, rfl⟩

theorem graphPhaseDet_insert {u : V} {U : Finset V} (hu : u ∉ U) {t : ℝ} (ht : 0 < t) :
    graphPhaseDet (G.induce (↑(insert u U) : Set V)) t =
      graphPhaseDet (G.induce (U : Set V)) t * ((t : ℂ) + graphRootIncrement G u U t) := by
  let e := insertIndex hu
  let B := G.induce (U : Set V)
  let b : U → ℂ := fun i => G.adjMatrix ℂ i.val u
  have he : ((G.induce (↑(insert u U) : Set V)).comap e).adjMatrix ℂ =
      joinedMatrix (0 : Matrix Unit Unit ℂ) () (B.adjMatrix ℂ) b := by
    ext (i | i) (j | j)
    · change G.adjMatrix ℂ u u = 0
      simp
    · change G.adjMatrix ℂ u j.val = star (rootColumn () b j i)
      simp [rootColumn, b, adjMatrix_apply, G.adj_comm u j.val]
    · change G.adjMatrix ℂ i.val u = rootColumn () b i j
      simp [rootColumn, b]
    · rfl
  rw [graphPhaseDet_comap_equiv _ e, graphPhaseDet, he, joinedMatrix,
    det_phaseMatrix_fromBlocks_root _ _ _ (B.isHermitian_adjMatrix ℂ) _ ht,
    Matrix.det_unique (n := Unit)]
  change _ = (phaseMatrix (B.adjMatrix ℂ) t).det * ((t : ℂ) + rootIncrement (B.adjMatrix ℂ) b t)
  simp [phaseMatrix]

private theorem graphPhaseDet_erase_induce {R : Finset V} (r : R) (t : ℝ) :
    graphPhaseDet ((G.induce (R : Set V)).induce (↑(univ.erase r) : Set R)) t =
      graphPhaseDet (G.induce (↑(R.erase r.val) : Set V)) t := by
  let e : ↥(univ.erase r) ≃ ↥(R.erase r.val) :=
    ⟨fun i => ⟨i.val.val, mem_erase.mpr ⟨fun he =>
      (mem_erase.mp i.prop).1 (Subtype.ext he), i.val.prop⟩⟩,
     fun j => ⟨⟨j.val, (mem_erase.mp j.prop).2⟩, mem_erase.mpr ⟨fun he =>
      (mem_erase.mp j.prop).1 (congrArg Subtype.val he), mem_univ _⟩⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact (graphPhaseDet_comap_equiv (G.induce (↑(R.erase r.val) : Set V)) e t).symm

variable {G} [Fintype V]

private theorem cut_det_update {u : V} {U : Finset V} (h : CutSide G u U)
    {t : ℝ} (ht : 0 < t) :
    let R := univ \ U
    graphPhaseDet G t = graphPhaseDet (G.induce (U : Set V)) t *
      (graphPhaseDet (G.induce (R : Set V)) t +
        graphRootIncrement G u U t * graphPhaseDet (G.induce (↑(R.erase u) : Set V)) t) := by
  intro R
  let A := G.induce (R : Set V)
  let B := G.induce (U : Set V)
  let r : R := ⟨u, h.mem_exterior⟩
  let b : U → ℂ := fun i => G.adjMatrix ℂ i.val u
  have hd : Disjoint R U := disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2
  have hu : R ∪ U = univ := (union_comm _ _).trans (union_sdiff_of_subset (subset_univ _))
  let e := partitionEquiv R U hd hu
  have edge (i : U) (j : R) : G.adjMatrix ℂ i.val j.val = rootColumn r b i j := by
    by_cases he : r = j
    · subst j
      simp [r, rootColumn, b]
    · have hn : j.val ≠ u := fun heq => he (Subtype.ext heq.symm)
      have ha := h.not_adj i.prop (mem_sdiff.mp j.prop).2 hn
      simp [rootColumn, he, adjMatrix_apply, ha]
  have he : (G.comap e).adjMatrix ℂ = joinedMatrix (A.adjMatrix ℂ) r (B.adjMatrix ℂ) b := by
    ext (i | i) (j | j)
    · rfl
    · change G.adjMatrix ℂ i.val j.val = star (rootColumn r b j i)
      rw [← edge]
      simp [adjMatrix_apply, G.adj_comm i.val j.val]
    · exact edge i j
    · rfl
  rw [graphPhaseDet_comap_equiv G e, graphPhaseDet, he, joinedMatrix,
    det_phaseMatrix_fromBlocks_root _ _ _ (B.isHermitian_adjMatrix ℂ) _ ht,
    det_add_single_diag, eraseMatrix_phaseMatrix, eraseMatrix_adjMatrix]
  change graphPhaseDet B t * (graphPhaseDet A t +
    graphRootIncrement G u U t * graphPhaseDet (A.induce (↑(univ.erase r) : Set R)) t) = _
  rw [show graphPhaseDet (A.induce (↑(univ.erase r) : Set R)) t =
    graphPhaseDet (G.induce (↑(R.erase u) : Set V)) t from graphPhaseDet_erase_induce G r t]

theorem CutSide.graphPhaseDet_sum {u : V} {U : Finset V} (h : CutSide G u U)
    {t : ℝ} (ht : 0 < t) :
    let W := (univ \ U).erase u
    graphPhaseDet G t =
      graphPhaseDet (G.induce (U : Set V)) t * graphPhaseDet (G.induce (W : Set V)) t *
        ((t : ℂ) + graphRootIncrement G u U t + graphRootIncrement G u W t) := by
  intro W
  have hu : u ∉ W := notMem_erase _ _
  have hdet := graphPhaseDet_insert G hu ht
  rw [show insert u W = univ \ U from insert_erase h.mem_exterior] at hdet
  rw [cut_det_update h ht, hdet]
  dsimp only [W]
  ring

end PositiveSquareEnergy
