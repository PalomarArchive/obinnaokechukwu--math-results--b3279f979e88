module

public import PositiveSquareEnergy.CopyIncrement

@[expose] public section

/-!
# Bipartite copies at a fixed root

The construction in `lem:copies` keeps every old index and places the
two new interior copies inside the group of the specified base vertex.
Each copy has its own coloring aligned with the original root.
-/

namespace PositiveSquareEnergy.Realization

universe u

variable {V J : Type u} {G : SimpleGraph V} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem copy_coloring (C : Matrix J J ℂ) (b : J → ℂ) (c : J → Fin 2)
    (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) (x : Fin 2) :
    ∃ d : J ⊕ J → Fin 2, (∀ i j, copyInterior C i j ≠ 0 → d i ≠ d j) ∧
      ∀ i, copyColumn c b i ≠ 0 → d i ≠ x := by
  obtain ⟨a, ha⟩ := exists_ne x
  let align (k : Fin 2) (j : J) := Equiv.swap k a (c j)
  refine ⟨Sum.elim (align 0) (align 1), ?_, ?_⟩
  · rintro (i | i) (j | j) hn
    · exact (Equiv.swap 0 a).injective.ne (hc i j hn)
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact (Equiv.swap 1 a).injective.ne (hc i j hn)
  · have hsep (k : Fin 2) (j : J) (hn : splitColumn c b k j ≠ 0) : align k j ≠ x := by
      have hj : c j = k := by
        by_contra h
        exact hn (by simp [splitColumn, h])
      simpa [align, hj] using ha
    rintro (i | i) hn
    · exact hsep 0 i hn
    · exact hsep 1 i hn

omit [Fintype J] [DecidableEq J] in
private theorem joined_cross (S : Realization G) (v : V) (D : Matrix J J ℂ) (d : J → ℂ)
    (i j : S.Index ⊕ J)
    (hd : Sum.elim S.group (fun _ => v) i ≠ Sum.elim S.group (fun _ => v) j)
    (hn : joinedMatrix S.matrix (S.root v) D d i j ≠ 0) :
    i = Sum.inl (S.root (Sum.elim S.group (fun _ => v) i)) ∧
      j = Sum.inl (S.root (Sum.elim S.group (fun _ => v) j)) := by
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨hi, hj⟩ := S.cross i j hd hn
    exact ⟨congrArg Sum.inl hi, congrArg Sum.inl hj⟩
  · have hi : S.root v = i := by
      by_contra h
      exact hn (by simp [joinedMatrix, rootColumn, h])
    subst i
    exact (hd (S.group_root v)).elim
  · have hj : S.root v = j := by
      by_contra h
      exact hn (by simp [joinedMatrix, rootColumn, h])
    subst j
    exact (hd (S.group_root v).symm).elim
  · exact (hd rfl).elim

omit [Fintype J] [DecidableEq J] in
private theorem joined_bipartite (S : Realization G) (v : V) (C : Matrix J J ℂ)
    (b : J → ℂ) (c : J → Fin 2) (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) :
    (SimpleGraph.fromRel fun i j =>
      Sum.elim S.group (fun _ => v) i = Sum.elim S.group (fun _ => v) j ∧
      joinedMatrix S.matrix (S.root v) (copyInterior C) (copyColumn c b) i j ≠ 0).IsBipartite := by
  obtain ⟨old⟩ := S.bipartite
  obtain ⟨d, hsep, hop⟩ := copy_coloring C b c hc (old (S.root v))
  let color := Sum.elim (fun i => old i) d
  have valid (i j : S.Index ⊕ (J ⊕ J)) (hne : i ≠ j)
      (hg : Sum.elim S.group (fun _ => v) i = Sum.elim S.group (fun _ => v) j)
      (hn : joinedMatrix S.matrix (S.root v) (copyInterior C) (copyColumn c b) i j ≠ 0) :
      color i ≠ color j := by
    rcases i with i | i <;> rcases j with j | j
    · exact old.valid ⟨fun h => hne (congrArg Sum.inl h), Or.inl ⟨hg, hn⟩⟩
    · have hi : S.root v = i := by
        by_contra h
        exact hn (by simp [joinedMatrix, rootColumn, h])
      subst i
      exact (hop j fun h => hn (by simp [joinedMatrix, rootColumn, h])).symm
    · have hj : S.root v = j := by
        by_contra h
        exact hn (by simp [joinedMatrix, rootColumn, h])
      subst j
      exact hop i fun h => hn (by simp [joinedMatrix, rootColumn, h])
    · exact hsep i j hn
  refine ⟨⟨color, ?_⟩⟩
  rintro i j ⟨hne, ⟨hg, hn⟩ | ⟨hg, hn⟩⟩
  · exact valid i j hne hg hn
  · exact (valid j i hne.symm hg hn).symm

/-- Keep the realization and adjoin both split copies at one base vertex. -/
noncomputable def adjoinCopies (S : Realization G) (v : V) (C : Matrix J J ℂ)
    (hC : C.IsHermitian) (b : J → ℂ) (c : J → Fin 2)
    (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) : Realization G where
  Index := S.Index ⊕ (J ⊕ J)
  group := Sum.elim S.group (fun _ => v)
  root x := Sum.inl (S.root x)
  group_root x := S.group_root x
  matrix := joinedMatrix S.matrix (S.root v) (copyInterior C) (copyColumn c b)
  hermitian := joinedMatrix_hermitian _ S.hermitian _ _ (copyInterior_hermitian C hC) _
  zero_diag := by
    have hz (i : J) : C i i = 0 := by
      by_contra h
      exact hc i i h rfl
    rintro (i | i | i)
    · exact S.zero_diag i
    · exact hz i
    · exact hz i
  support := S.support
  edgeBound := S.edgeBound
  triangleCondition := S.triangleCondition
  cross := by
    exact joined_cross S v _ _
  bipartite := by
    exact joined_bipartite S v C b c hc

theorem adjoinCopies_base (S : Realization G) (v : V) (C : Matrix J J ℂ)
    (hC : C.IsHermitian) (b : J → ℂ) (c : J → Fin 2)
    (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) :
    (S.adjoinCopies v C hC b c hc).base = S.base := rfl

end PositiveSquareEnergy.Realization
