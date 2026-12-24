module
public import OrdinalGraphEmbeddings.IntegralCovering
public import OrdinalGraphEmbeddings.FullCutClass
import all OrdinalGraphEmbeddings.FiniteCuts

/-! # The one-comparison minimum is the minimum ordinal-product dimension

This connects the actual repeated well-order representation to the
literal weak product-embedding class, respecting both directions of
each edge and the true least finite dimension. -/
@[expose] public section
open scoped Ordinal
namespace OrdinalGraphEmbeddings
universe u v

theorem comparisonDimension_side_mem {V : Type u} {s : ℕ}
    (orders : Fin s→V→V→Prop) (x y : V) (i : Fin s) :
    i∈comparisonSide orders x y ↔ orders i x y := by
  classical
  unfold comparisonSide
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem edge_exists {V : Type u} {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) :
    ∃ x y,G.Adj x y := by
  obtain ⟨e,he⟩ := hG
  revert he
  refine e.inductionOn (fun x y he=>?_ )
  exact ⟨x,y,he⟩

theorem repeated_one_iff_fullCutClass {V : Type u} (G : SimpleGraph V) (s : ℕ) :
    Nonempty (RepeatedRepresentation G 1 s) ↔ InCutClass G (fullCoordinateCuts s) := by
  classical
  constructor
  · rintro ⟨rep⟩
    refine ⟨⟨rep.orders,rep.wellOrdered,?_⟩⟩
    intro x y hxy
    let P := comparisonSide rep.orders x y
    have hP : P.Nonempty := Finset.card_pos.mp (rep.compares hxy)
    have hcomp : comparisonSide rep.orders y x=Pᶜ := by
      ext j
      rw [comparisonDimension_side_mem,Finset.mem_compl,comparisonDimension_side_mem]
      let _ : IsWellOrder V (rep.orders j) := rep.wellOrdered j
      constructor
      · exact asymm_of _
      · intro h
        rcases trichotomous_of (rep.orders j) x y with h'|he|h'
        · exact (h h').elim
        · exact (hxy.ne he).elim
        · exact h'
    have hPc : Pᶜ.Nonempty := hcomp ▸ Finset.card_pos.mp (rep.compares hxy.symm)
    let D := coordinateCutOfSide P hP hPc
    refine ⟨D,mem_fullCoordinateCuts D,?_⟩
    change ({P,Pᶜ}:Finset (Finset (Fin s)))={P,comparisonSide rep.orders y x}
    rw [hcomp]
  · rintro ⟨rep⟩
    refine ⟨⟨rep.orders,rep.wellOrdered,?_⟩⟩
    intro x y hxy
    obtain ⟨D,_,hD⟩ := rep.realizes hxy
    obtain ⟨P,hP,hPc,hcut⟩ := D.property
    have hm : comparisonSide rep.orders x y∈D.val := by
      rw [hD]
      exact Finset.mem_insert_self _ _
    rw [hcut] at hm
    apply Finset.card_pos.mpr
    rcases Finset.mem_insert.mp hm with he|he
    · exact he.symm ▸ hP
    · exact (Finset.mem_singleton.mp he).symm ▸ hPc

theorem repeated_one_dimension_ge_two {V : Type u} {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) {s : ℕ} (rep : RepeatedRepresentation G 1 s) : 2≤s := by
  obtain ⟨x,y,hxy⟩ := edge_exists hG
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (rep.compares hxy)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (rep.compares hxy.symm)
  have hi' := (comparisonDimension_side_mem _ _ _ _).mp hi
  have hj' := (comparisonDimension_side_mem _ _ _ _).mp hj
  have hne : i≠j := by
    intro he
    subst j
    let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
    exact asymm_of (rep.orders i) hi' hj'
  by_contra! hn
  apply hne
  apply Fin.ext
  have h₁ := i.isLt
  have h₂ := j.isLt
  omega

theorem product_embedding_dimension_ge_two {V : Type u} {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) {s : ℕ} {α : Ordinal.{v}}
    (f : WeakEmbedding G (ordinalProductGraph s α)) : 2≤s := by
  obtain ⟨x,y,hxy⟩ := edge_exists hG
  obtain ⟨i,j,hi,hj⟩ := f.val.map_adj hxy
  have hne : i≠j := by
    intro he;subst j
    exact lt_asymm hi hj
  by_contra! hn
  apply hne
  apply Fin.ext
  have h₁ := i.isLt
  have h₂ := j.isLt
  omega

/-- Adding well-orders cannot destroy an existing one-comparison
representation; padding uses a genuine fixed well-order on vertices. -/
noncomputable def padRepeatedOne {V : Type u} {G : SimpleGraph V} {r s : ℕ}
    (hrs : r≤s) (rep : RepeatedRepresentation G 1 r) : RepeatedRepresentation G 1 s := by
  classical
  let orders (j : Fin s) (x y : V) : Prop :=
    if h : j.val<r then rep.orders ⟨j.val,h⟩ x y else WellOrderingRel x y
  refine ⟨orders,?_,?_⟩
  · intro j
    by_cases h : j.val<r
    · simpa [orders,h] using rep.wellOrdered ⟨j.val,h⟩
    · simpa [orders,h] using (inferInstance : IsWellOrder V WellOrderingRel)
  · intro x y hxy
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (rep.compares hxy)
    apply Finset.card_pos.mpr
    refine ⟨Fin.castLE hrs j,(comparisonDimension_side_mem _ _ _ _).mpr ?_⟩
    simpa [orders,j.isLt] using (comparisonDimension_side_mem _ _ _ _).mp hj

theorem D_one_le_iff_repeated {V : Type u} (G : SimpleGraph V) (s : ℕ) :
    D_b G 1≤(s:ℕ∞) ↔ Nonempty (RepeatedRepresentation G 1 s) := by
  constructor
  · intro h
    have he : ∃ t,Nonempty (RepeatedRepresentation G 1 t) := by
      by_contra! hn
      rw [(D_b_eq_top_iff G 1).mpr hn] at h
      exact (not_le_of_gt (ENat.natCast_lt_top s)) h
    obtain ⟨t,rep,ht⟩ := D_b_attained G 1 he
    rw [ht] at h
    exact ⟨padRepeatedOne (ENat.natCast_le_natCast.mp h) rep⟩
  · rintro ⟨rep⟩
    exact D_b_le rep

theorem D_one_le_iff_embedding {V : Type u} (G : SimpleGraph V) (hG : G.edgeSet.Nonempty) (s : ℕ) :
    D_b G 1≤(s:ℕ∞) ↔ ∃ α : Ordinal.{u},Nonempty (WeakEmbedding G (ordinalProductGraph s α)) := by
  constructor
  · intro h
    obtain ⟨rep⟩ := (D_one_le_iff_repeated G s).mp h
    exact exists_ordinalProductWeakEmbedding_of_inFullCutClass (repeated_one_dimension_ge_two hG rep)
      ((repeated_one_iff_fullCutClass G s).mp ⟨rep⟩)
  · rintro ⟨α,⟨f⟩⟩
    apply (D_one_le_iff_repeated G s).mpr
    apply (repeated_one_iff_fullCutClass G s).mpr
    exact inFullCutClass_of_ordinalProductHom (product_embedding_dimension_ge_two hG f) f.val

noncomputable def minimumProductDimension {V : Type u} (G : SimpleGraph V) : ℕ∞ :=
  sInf {d | ∃ s : ℕ, (∃ α : Ordinal.{u},Nonempty (WeakEmbedding G (ordinalProductGraph s α))) ∧
    d=(s:ℕ∞)}

theorem D_one_eq_minimumProductDimension {V : Type u} (G : SimpleGraph V) (hG : G.edgeSet.Nonempty) :
    D_b G 1=minimumProductDimension G := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨s,he,rfl⟩
    exact (D_one_le_iff_embedding G hG s).mpr he
  · apply D_b_lower
    intro s rep
    apply sInf_le
    exact ⟨s,(D_one_le_iff_embedding G hG s).mp (D_b_le rep),rfl⟩

theorem D_one_eq_nat_iff_minimum {V : Type u} (G : SimpleGraph V) (hG : G.edgeSet.Nonempty)
    (s : ℕ) : D_b G 1=(s:ℕ∞) ↔
      (∃ α : Ordinal.{u},Nonempty (WeakEmbedding G (ordinalProductGraph s α))) ∧
      ∀ t : ℕ,(∃ α : Ordinal.{u},Nonempty (WeakEmbedding G (ordinalProductGraph t α))) → s≤t := by
  constructor
  · intro h
    refine ⟨(D_one_le_iff_embedding G hG s).mp h.le,?_⟩
    intro t ht
    exact ENat.natCast_le_natCast.mp (h.symm ▸ (D_one_le_iff_embedding G hG t).mpr ht)
  · rintro ⟨hs,h⟩
    apply le_antisymm ((D_one_le_iff_embedding G hG s).mpr hs)
    apply D_b_lower
    intro t rep
    exact ENat.natCast_le_natCast.mpr (h t ((D_one_le_iff_embedding G hG t).mp (D_b_le rep)))

theorem D_one_eq_top_iff_no_embedding {V : Type u} (G : SimpleGraph V) (hG : G.edgeSet.Nonempty) :
    D_b G 1=⊤ ↔ ¬∃ s : ℕ,∃ α : Ordinal.{u},Nonempty (WeakEmbedding G (ordinalProductGraph s α)) := by
  constructor
  · intro h he
    obtain ⟨s,hs⟩ := he
    have hle := (D_one_le_iff_embedding G hG s).mpr hs
    rw [h] at hle
    exact (not_le_of_gt (ENat.natCast_lt_top s)) hle
  · intro h
    apply (D_b_eq_top_iff G 1).mpr
    intro s
    refine ⟨fun rep=>?_⟩
    exact h ⟨s,(D_one_le_iff_embedding G hG s).mp (D_b_le rep)⟩

end OrdinalGraphEmbeddings
