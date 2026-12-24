module
public import OrdinalGraphEmbeddings.PaletteRamsey
import all OrdinalGraphEmbeddings.CutNecessity
public import Mathlib.Data.Finset.Card

/-! # Exact finite partitions underlying arbitrary colour tables

The block at a point is the nonempty class containing that point.
Distinct blocks are disjoint and their union is the full finite domain.
A class assignment can be labelled by any palette admitting an injective
map from its finite block set. -/
@[expose] public section
universe u w
namespace OrdinalGraphEmbeddings

/-- A finite partition specified by the actual block containing each point. -/
structure ColorPartition (X : Type u) [DecidableEq X] where
  block : X → Finset X
  mem_block : ∀ x, x∈block x
  same_block : ∀ x y, y∈block x → block y=block x

section Partitions
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- There are only finitely many partitions of a fixed finite domain,
regardless of the size of the palette. -/
theorem ColorPartition.finite : Finite (ColorPartition X) := by
  apply Finite.of_injective ColorPartition.block
  intro P Q h
  cases P
  cases Q
  cases h
  rfl

def ColorPartition.parts (P : ColorPartition X) : Finset (Finset X) :=
  Finset.univ.image P.block

def ColorPartition.classOf (P : ColorPartition X) (x : X) : {C // C∈P.parts} :=
  ⟨P.block x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩

theorem ColorPartition.parts_nonempty_members (P : ColorPartition X) :
    ∀ C∈P.parts,C.Nonempty := by
  intro C hC
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨x,P.mem_block x⟩

theorem ColorPartition.parts_cover (P : ColorPartition X) :
    ∀ x : X,∃! C : Finset X,C∈P.parts ∧ x∈C := by
  intro x
  refine ⟨P.block x,⟨(P.classOf x).property,P.mem_block x⟩,?_⟩
  rintro C ⟨hC,hx⟩
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hC
  exact (P.same_block y x hx).symm

theorem ColorPartition.parts_pairwise_disjoint (P : ColorPartition X) :
    ∀ C∈P.parts,∀ D∈P.parts,C≠D → Disjoint C D := by
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro x hxC hxD
  obtain ⟨_,_,hUnique⟩ := P.parts_cover x
  exact hne ((hUnique C ⟨hC,hxC⟩).trans (hUnique D ⟨hD,hxD⟩).symm)

theorem ColorPartition.parts_card_le (P : ColorPartition X) :
    P.parts.card≤Fintype.card X := by
  simpa [ColorPartition.parts] using
    (Finset.card_image_le (s:=Finset.univ) (f:=P.block))

/-- Every literal finite partition with unique membership can be used as
a ColorPartition, with exactly the given blocks. -/
noncomputable def ColorPartition.fromParts (parts : Finset (Finset X))
    (hCover : ∀ x : X,∃! C : Finset X,C∈parts ∧ x∈C) : ColorPartition X := by
  classical
  let block (x : X) := Classical.choose (hCover x).exists
  have hb (x : X) : block x∈parts ∧ x∈block x :=
    Classical.choose_spec (hCover x).exists
  refine ⟨block,fun x=>(hb x).2,?_⟩
  intro x y hy
  exact (hCover y).unique (hb y) ⟨(hb x).1,hy⟩

theorem ColorPartition.fromParts_parts (parts : Finset (Finset X))
    (hCover : ∀ x : X,∃! C : Finset X,C∈parts ∧ x∈C)
    (hNonempty : ∀ C∈parts,C.Nonempty) :
    (ColorPartition.fromParts parts hCover).parts=parts := by
  classical
  let P := ColorPartition.fromParts parts hCover
  ext C
  constructor
  · rintro hC
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
    exact (Classical.choose_spec (hCover x).exists).1
  · intro hC
    obtain ⟨x,hx⟩ := hNonempty C hC
    have hb : P.block x∈parts ∧ x∈P.block x := Classical.choose_spec (hCover x).exists
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(hCover x).unique hb ⟨hC,hx⟩⟩

/-- The actual colour class of a fixed colour, including its finite members. -/
noncomputable def actualColourClass {Q : Type w} (c : X→Q) (q : Q) : Finset X := by
  classical
  exact Finset.univ.filter (fun x=>c x=q)

omit [DecidableEq X] in
theorem actualColourClass_mem {Q : Type w} (c : X→Q) (q : Q) (x : X) :
    x∈actualColourClass c q ↔ c x=q := by
  classical
  simp [actualColourClass]

/-- Every (possibly infinitely valued) colour table induces an actual finite
partition with exactly its nonempty colour fibres. -/
noncomputable def partitionOfColor {Q : Type w} (c : X→Q) : ColorPartition X :=
  ⟨fun x=>actualColourClass c (c x),fun x=>(actualColourClass_mem c _ x).mpr rfl,
    fun x y h=>by
      have he := (actualColourClass_mem c _ y).mp h
      exact congrArg (actualColourClass c) he⟩

theorem partitionOfColor_class_eq_iff {Q : Type w} (c : X→Q) (x y : X) :
    (partitionOfColor c).classOf x=(partitionOfColor c).classOf y ↔ c x=c y := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    have hx : x∈actualColourClass c (c x) := (actualColourClass_mem c _ _).mpr rfl
    change actualColourClass c (c x)=actualColourClass c (c y) at h'
    exact (actualColourClass_mem c _ _).mp (h' ▸ hx)
  · intro h
    apply Subtype.ext
    exact congrArg (actualColourClass c) h

/-- Each actual nonempty block can be labelled by its unique original colour. -/
noncomputable def partitionColorLabel {Q : Type w} (c : X→Q) :
    {C // C∈(partitionOfColor c).parts} → Q := by
  classical
  intro C
  exact c (Classical.choose (Finset.mem_image.mp C.property))

theorem partitionColorLabel_classOf {Q : Type w} (c : X→Q) (x : X) :
    partitionColorLabel c ((partitionOfColor c).classOf x)=c x := by
  classical
  let y := Classical.choose (Finset.mem_image.mp ((partitionOfColor c).classOf x).property)
  have hy := (Classical.choose_spec (Finset.mem_image.mp ((partitionOfColor c).classOf x).property)).2
  have hh : (partitionOfColor c).classOf y=(partitionOfColor c).classOf x := Subtype.ext hy
  exact (partitionOfColor_class_eq_iff c y x).mp hh

/-- The genuine block set admits an injection into the original palette. -/
noncomputable def partitionColorEmbedding {Q : Type w} (c : X→Q) :
    {C // C∈(partitionOfColor c).parts} ↪ Q :=
  ⟨partitionColorLabel c,by
    intro C D h
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp C.property
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp D.property
    have hx' : (partitionOfColor c).classOf x=C := Subtype.ext hx
    have hy' : (partitionOfColor c).classOf y=D := Subtype.ext hy
    rw [←hx',←hy',partitionColorLabel_classOf,partitionColorLabel_classOf] at h
    exact hx'.symm.trans (((partitionOfColor_class_eq_iff c x y).mpr h).trans hy')⟩

theorem partitionOfColor_parts_card_le_palette {Q : Type w} [Fintype Q] (c : X→Q) :
    (partitionOfColor c).parts.card≤Fintype.card Q := by
  have h := Fintype.card_le_of_injective (partitionColorEmbedding c) (partitionColorEmbedding c).injective
  simpa using h

end Partitions

section Tables
variable {r s : ℕ} {A : CutFamily r} {B : CutFamily s}

/-- The source bound min(|Q|,|B|) in cardinal form: the actual
nonempty block set has at most B.card elements and embeds in Q, even
when Q is infinite. -/
theorem cutColourClasses_bound (B : CutFamily s) {Q : Type w}
    (c : {D // D∈B}→Q) :
    (partitionOfColor c).parts.card≤B.card ∧
    Nonempty ({C // C∈(partitionOfColor c).parts} ↪ Q) := by
  classical
  exact ⟨by simpa using (partitionOfColor c).parts_card_le,⟨partitionColorEmbedding c⟩⟩

theorem cutColourClasses_finite_bound (B : CutFamily s) {Q : Type w}
    [Fintype Q] (c : {D // D∈B}→Q) :
    (partitionOfColor c).parts.card≤min (Fintype.card Q) B.card :=
  le_min (partitionOfColor_parts_card_le_palette c) (cutColourClasses_bound B c).1

/-- Number of actual blocks hit by the permitted pullback cuts. -/
noncomputable def pullbackBlocks (P : ColorPartition {D // D∈B}) (φ : Fin s→Fin r)
    (hφ : CutAdmissible A B φ) : Finset {C // C∈P.parts} := by
  classical
  exact Finset.univ.image (fun D=>P.classOf (cutPullbackMap φ hφ D))

/-- The number of pullback blocks is exactly the number of actual
colours occurring on the same surviving host cuts. -/
theorem pullbackBlocks_card_eq_colours (A : CutFamily r) (B : CutFamily s)
    {Q : Type w} [DecidableEq Q] (c : {D // D∈B}→Q)
    (φ : Fin s→Fin r) (hφ : CutAdmissible A B φ) :
    (pullbackBlocks (partitionOfColor c) φ hφ).card =
      (Finset.univ.image (fun D => c (cutPullbackMap φ hφ D))).card := by
  classical
  let label := partitionColorEmbedding c
  have h : (pullbackBlocks (partitionOfColor c) φ hφ).image label =
      Finset.univ.image (fun D => c (cutPullbackMap φ hφ D)) := by
    unfold pullbackBlocks
    rw [Finset.image_image]
    congr 1
    funext D
    exact partitionColorLabel_classOf c _
  rw [←h,Finset.card_image_of_injective _ label.injective]

/-- All true finite partitions with no more blocks than the palette
can label satisfy the same admissible-map test. -/
def CutPartitionCondition (A : CutFamily r) (B : CutFamily s) (Q : Type w) (d : ℕ) : Prop :=
  ∀ (P : ColorPartition {D // D∈B}), Nonempty ({C // C∈P.parts} ↪ Q) →
    ∃ (φ : Fin s→Fin r) (hφ : CutAdmissible A B φ),(pullbackBlocks P φ hφ).card≤d

/-- Exact arbitrary-palette table/partition equivalence: only the
partition of the finite host cut family into nonempty colour classes
matters, not the names of the colours or the cardinality of the whole
unused palette. -/
theorem cutTableCondition_iff_partitionCondition (A : CutFamily r) (B : CutFamily s)
    (Q : Type w) (d : ℕ) :
    CutTableCondition A B Q d ↔ CutPartitionCondition A B Q d := by
  classical
  constructor
  · intro h P ⟨label⟩
    let c (E : {D // D∈B}) := label (P.classOf E)
    obtain ⟨φ,hφ,pal,hcard,hpal⟩ := h c
    refine ⟨φ,hφ,?_⟩
    have hsub : (pullbackBlocks P φ hφ).image label ⊆ pal := by
      rintro x hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hC
      exact hpal D (cutPullbackMap φ hφ D) (cutPullbackMap_val φ hφ D)
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ label.injective] at hh
    exact hh.trans hcard
  · intro h c
    let P := partitionOfColor c
    let label := partitionColorEmbedding c
    obtain ⟨φ,hφ,hcard⟩ := h P ⟨label⟩
    let pal := (pullbackBlocks P φ hφ).image label
    refine ⟨φ,hφ,pal,Finset.card_image_le.trans hcard,?_⟩
    intro D E hE
    have he : cutPullbackMap φ hφ D=E := by
      apply Subtype.ext
      apply Subtype.ext
      exact (cutPullbackMap_val φ hφ D).trans hE.symm
    apply Finset.mem_image.mpr
    refine ⟨P.classOf (cutPullbackMap φ hφ D),Finset.mem_image.mpr ⟨D,Finset.mem_univ _,rfl⟩,?_⟩
    change partitionColorLabel c ((partitionOfColor c).classOf (cutPullbackMap φ hφ D))=c E
    rw [he,partitionColorLabel_classOf]

end Tables
end OrdinalGraphEmbeddings
