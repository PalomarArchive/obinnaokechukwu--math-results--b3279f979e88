module
public import OrdinalGraphEmbeddings.FullCuts
import all OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.FiniteCuts

/-! # The full-cut class and genuine ordinal product embeddings -/

public section
open scoped Ordinal
universe u v

namespace OrdinalGraphEmbeddings

private theorem fullClass_comparisonSide_mem {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) (i : Fin r) :
    i ∈ comparisonSide orders x y ↔ orders i x y := by
  classical
  unfold comparisonSide
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem fullClass_pair_nonempty {r : ℕ} (D : CoordinateCut r)
    (S : Finset (Fin r)) (hS : S ∈ D.val) : S.Nonempty := by
  obtain ⟨P, hP, hPc, hD⟩ := D.property
  rw [hD] at hS
  rcases Finset.mem_insert.mp hS with h | h
  · exact h.symm ▸ hP
  · exact (Finset.mem_singleton.mp h).symm ▸ hPc

-- The hypothesis restricts the source to nonempty full cut families, but
-- the individual Hom argument works in every dimension.
set_option linter.unusedVariables false in
/-- A homomorphism suffices: tie-break equality of image coordinates on the domain. -/
theorem inFullCutClass_of_ordinalProductHom {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} {G : SimpleGraph V} {α : Ordinal.{v}}
    (f : G →g ordinalProductGraph r α) :
    InCutClass G (fullCoordinateCuts r) := by
  classical
  let val (i : Fin r) (x : V) : Ordinal.{v} := (f x i).val
  let orders (i : Fin r) (x y : V) : Prop :=
    val i x < val i y ∨ (val i x = val i y ∧ WellOrderingRel x y)
  have well (i : Fin r) : IsWellOrder V (orders i) := by
    refine { trichotomous := ?_, wf := ?_ }
    · intro x y hxy hyx
      rcases lt_trichotomy (val i x) (val i y) with h | h | h
      · exact (hxy (Or.inl h)).elim
      · rcases trichotomous_of WellOrderingRel x y with hw | he | hw
        · exact (hxy (Or.inr ⟨h, hw⟩)).elim
        · exact he
        · exact (hyx (Or.inr ⟨h.symm, hw⟩)).elim
      · exact (hyx (Or.inl h)).elim
    · let key (x : V) := (val i x, x)
      have lexwf : WellFounded (Prod.Lex ((· < ·) : Ordinal.{v} → Ordinal.{v} → Prop)
          (WellOrderingRel (α := V))) :=
        WellFounded.prod_lex wellFounded_lt IsWellOrder.wf
      exact (InvImage.wf key lexwf).mono (fun _ _ h ↦ Prod.lex_def.mpr h)
  refine ⟨⟨orders, well, ?_⟩⟩
  intro x y hxy
  obtain ⟨i, j, hi, hj⟩ := f.map_adj hxy
  let P := comparisonSide orders x y
  have hcomp : comparisonSide orders y x = Pᶜ := by
    ext k
    rw [fullClass_comparisonSide_mem, Finset.mem_compl, fullClass_comparisonSide_mem]
    let _ : IsWellOrder V (orders k) := well k
    constructor
    · exact asymm_of (orders k)
    · intro noForward
      rcases trichotomous_of (orders k) x y with forward | eq | back
      · exact (noForward forward).elim
      · exact (hxy.ne eq).elim
      · exact back
  have hP : P.Nonempty := ⟨i, (fullClass_comparisonSide_mem _ _ _ _).mpr (Or.inl hi)⟩
  have hPc : Pᶜ.Nonempty := hcomp ▸
    ⟨j, (fullClass_comparisonSide_mem _ _ _ _).mpr (Or.inl hj)⟩
  let D := coordinateCutOfSide P hP hPc
  refine ⟨D, mem_fullCoordinateCuts D, ?_⟩
  change ({P, Pᶜ} : Finset (Finset (Fin r))) = {P, comparisonSide orders y x}
  rw [hcomp]

/-- The position in each well-order gives an injective edge-preserving map. -/
theorem exists_ordinalProductWeakEmbedding_of_inFullCutClass {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} {G : SimpleGraph V}
    (hG : InCutClass G (fullCoordinateCuts r)) :
    ∃ α : Ordinal.{u}, Nonempty (WeakEmbedding G (ordinalProductGraph r α)) := by
  classical
  obtain ⟨rep⟩ := hG
  let typ (i : Fin r) : Ordinal.{u} := by
    let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
    exact Ordinal.type (rep.orders i)
  let rank (i : Fin r) (x : V) : Ordinal.{u} := by
    let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
    exact Ordinal.typein (rep.orders i) x
  let α : Ordinal.{u} := Finset.univ.sup typ
  let pos (x : V) (i : Fin r) : Set.Iio α := ⟨rank i x, by
    let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
    exact (Ordinal.typein_lt_type (rep.orders i) x).trans_le
      (Finset.le_sup (f := typ) (Finset.mem_univ i))⟩
  have pos_lt (i : Fin r) {x y : V} (h : rep.orders i x y) : pos x i < pos y i := by
    let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
    exact (Ordinal.typein_lt_typein (rep.orders i)).mpr h
  let hom : G →g ordinalProductGraph r α := ⟨pos, by
    intro x y h
    obtain ⟨D, _, hD⟩ := rep.realizes h
    let P := comparisonSide rep.orders x y
    let Q := comparisonSide rep.orders y x
    have hP : P ∈ D.val := hD.symm ▸ Finset.mem_insert_self P {Q}
    have hQ : Q ∈ D.val := hD.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self Q)
    obtain ⟨i, hi⟩ := fullClass_pair_nonempty D P hP
    obtain ⟨j, hj⟩ := fullClass_pair_nonempty D Q hQ
    exact ⟨i, j, pos_lt i ((fullClass_comparisonSide_mem _ _ _ _).mp hi),
      pos_lt j ((fullClass_comparisonSide_mem _ _ _ _).mp hj)⟩⟩
  refine ⟨α, ⟨hom, ?_⟩⟩
  intro x y h
  let i : Fin r := ⟨0, by omega⟩
  let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  apply Ordinal.typein_injective (rep.orders i)
  exact congrArg Subtype.val (congrFun h i)

/-- For nonempty full cut families, the represented graphs are precisely the product class. -/
theorem inFullCutClass_iff_exists_ordinalProductWeakEmbedding {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} (G : SimpleGraph V) :
    InCutClass G (fullCoordinateCuts r) ↔
      ∃ α : Ordinal.{u}, Nonempty (WeakEmbedding G (ordinalProductGraph r α)) := by
  refine ⟨exists_ordinalProductWeakEmbedding_of_inFullCutClass hr, ?_⟩
  rintro ⟨_, ⟨f⟩⟩
  exact inFullCutClass_of_ordinalProductHom hr f.val

end OrdinalGraphEmbeddings
