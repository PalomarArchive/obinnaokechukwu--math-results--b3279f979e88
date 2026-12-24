module
public import OrdinalGraphEmbeddings.CutNecessity
public import OrdinalGraphEmbeddings.ErdosRado
public import OrdinalGraphEmbeddings.SortedArcs
public import Mathlib.Data.Finset.Sort
import all OrdinalGraphEmbeddings.CutNecessity
import all OrdinalGraphEmbeddings.SortedArcs
import all OrdinalGraphEmbeddings.FiniteCuts

/-! # Arbitrary-palette cut tables and their canonical separated host

The sorted pair construction and its uniqueness are independent of the
ground order. A homogeneous table on the actual unordered host edges then
allows the source's ordinal block embedding. -/
public section
open scoped Ordinal
universe u v w z

namespace OrdinalGraphEmbeddings

section PairTable
variable {X : Type u} [LinearOrder X] {s : ℕ}

/-- One selected entry in each adjacent pair of a sorted 2s-entry list. -/
def cutPairTuple (a : Fin (2*s) ↪o X) (pick : Fin s → Bool) : IncreasingTuple X s :=
  OrderEmbedding.ofStrictMono (fun k ↦ a (pairedSlot k (pick k)))
    (a.strictMono.comp (pairedChoice_strictMono pick))

theorem cutPairTuple_separated (a : Fin (2*s) ↪o X) (pick : Fin s → Bool) :
    Separated (cutPairTuple a pick) (cutPairTuple a (fun k ↦ !(pick k))) ∧
      (∀ k, cutPairTuple a pick k < cutPairTuple a (fun j ↦ !(pick j)) k ↔ pick k = false) := by
  constructor
  · constructor
    · intro k heq
      have hi := a.injective (show a (pairedSlot k (pick k)) =
        a (pairedSlot k (!(pick k))) from heq)
      have hv := congrArg Fin.val hi
      cases h : pick k <;> simp [pairedSlot, h] at hv
    · intro i j hij
      have hij' : i < j := by change i.val < j.val; omega
      change max (a (pairedSlot i (pick i))) (a (pairedSlot i (!(pick i)))) <
        min (a (pairedSlot j (pick j))) (a (pairedSlot j (!(pick j))))
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨a.strictMono (pairedSlot_cross hij' _ _), a.strictMono (pairedSlot_cross hij' _ _)⟩,
        ⟨a.strictMono (pairedSlot_cross hij' _ _), a.strictMono (pairedSlot_cross hij' _ _)⟩⟩
  · intro k
    change a (pairedSlot k (pick k)) < a (pairedSlot k (!(pick k))) ↔ pick k = false
    rw [a.lt_iff_lt]
    cases h : pick k
    · simpa [h] using pairedSlot_low_high k
    · simpa [h] using not_lt_of_ge (pairedSlot_low_high k).le

/-- Actual sorted list of entries of a separated pair, ordered by blocks. -/
def cutPairedEntries (x y : IncreasingTuple X s) (j : Fin (2*s)) : X :=
  let k := pairedCoordinate j
  if j.val % 2 = 0 then min (x k) (y k) else max (x k) (y k)

theorem cutPairedEntries_at_slot (x y : IncreasingTuple X s) (k : Fin s) (b : Bool) :
    cutPairedEntries x y (pairedSlot k b) = if b then max (x k) (y k) else min (x k) (y k) := by
  cases b with
  | false =>
    have hc : pairedCoordinate (pairedSlot k false) = k := Fin.ext (by
      change (2*k.val+0)/2 = k.val
      omega)
    have hp : (pairedSlot k false).val % 2 = 0 := by
      change (2*k.val+0)%2 = 0
      omega
    simp [cutPairedEntries, hc, hp]
  | true =>
    have hc : pairedCoordinate (pairedSlot k true) = k := Fin.ext (by
      change (2*k.val+1)/2 = k.val
      omega)
    have hp : (pairedSlot k true).val % 2 ≠ 0 := by
      change (2*k.val+1)%2 ≠ 0
      omega
    simp [cutPairedEntries, hc, hp]

theorem cutPairedEntries_strictMono {x y : IncreasingTuple X s}
    (h : Separated x y) : StrictMono (cutPairedEntries x y) := by
  intro p q hpq
  let a := pairedCoordinate p
  let b := pairedCoordinate q
  have hpq' : p.val < q.val := hpq
  have hab : a.val ≤ b.val := by
    dsimp [a,b,pairedCoordinate]
    omega
  have hpUpper : cutPairedEntries x y p ≤ max (x a) (y a) := by
    change (if p.val%2 = 0 then min (x a) (y a) else max (x a) (y a)) ≤ _
    split
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact le_rfl
  have hqLower : min (x b) (y b) ≤ cutPairedEntries x y q := by
    change _ ≤ (if q.val%2 = 0 then min (x b) (y b) else max (x b) (y b))
    split
    · exact le_rfl
    · exact (min_le_left _ _).trans (le_max_left _ _)
  by_cases hEq : a = b
  · have hHalf : p.val/2 = q.val/2 := congrArg Fin.val hEq
    have hpEven : p.val%2 = 0 := by omega
    have hqOdd : q.val%2 ≠ 0 := by omega
    change (if p.val%2 = 0 then min (x a) (y a) else max (x a) (y a)) <
      (if q.val%2 = 0 then min (x b) (y b) else max (x b) (y b))
    rw [ite_eq_left hpEven, ite_eq_right hqOdd, ← hEq]
    exact min_lt_max.mpr (h.1 a)
  · have hne : a.val ≠ b.val := fun heq ↦ hEq (Fin.ext heq)
    have haSucc : a.val+1 < s := by have hb := b.isLt; omega
    let c : Fin s := ⟨a.val+1,haSucc⟩
    have hc : c ≤ b := by change a.val+1 ≤ b.val; omega
    have hgap : max (x a) (y a) < min (x c) (y c) := h.2 a c rfl
    have hmin : min (x c) (y c) ≤ min (x b) (y b) :=
      min_le_min (x.monotone hc) (y.monotone hc)
    exact hpUpper.trans_lt (hgap.trans_le (hmin.trans hqLower))

def cutSortedEntries {x y : IncreasingTuple X s} (h : Separated x y) : Fin (2*s) ↪o X :=
  OrderEmbedding.ofStrictMono (cutPairedEntries x y) (cutPairedEntries_strictMono h)

/-- The support of a separated pair really has size 2s. -/
def cutEntrySet {x y : IncreasingTuple X s} (h : Separated x y) :
    {B : Finset X // B.card = 2*s} :=
  ⟨Finset.univ.map (cutSortedEntries h).toEmbedding,by simp⟩

theorem cutEntrySet_sorted {x y : IncreasingTuple X s} (h : Separated x y) :
    (cutEntrySet h).val.orderEmbOfFin (cutEntrySet h).property = cutSortedEntries h := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem cutEntrySet_subset {x y : IncreasingTuple X s} (h : Separated x y)
    (Z : Set X) (hx : ∀ i,x i∈Z) (hy : ∀ i,y i∈Z) :
    (↑(cutEntrySet h).val : Set X) ⊆ Z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
  change cutPairedEntries x y j∈Z
  unfold cutPairedEntries
  split
  · by_cases h : x (pairedCoordinate j) ≤ y (pairedCoordinate j)
    · rw [min_eq_left h];exact hx _
    · rw [min_eq_right (le_of_not_ge h)];exact hy _
  · by_cases h : x (pairedCoordinate j) ≤ y (pairedCoordinate j)
    · rw [max_eq_right h];exact hy _
    · rw [max_eq_left (le_of_not_ge h)];exact hx _

private noncomputable def cutPick (D : CoordinateCut s) : Fin s → Bool :=
  fun i ↦ decide (i ∉ D.property.choose)

private theorem cutPick_side (D : CoordinateCut s) (k : Fin s) :
    cutPick D k=false ↔ k∈D.property.choose := by
  classical
  simp [cutPick]

/-- The unique orientation selected for a cut on a given 2s-element set. -/
noncomputable def cutTableEdge (hs : 1≤s) (B : CutFamily s)
    (U : {U : Finset X // U.card=2*s}) (D : {D // D∈B}) :
    (separatedCutGraph (X:=X) hs B).edgeSet := by
  classical
  let a := U.val.orderEmbOfFin U.property
  let pick := cutPick D.val
  let x := cutPairTuple a pick
  let y := cutPairTuple a (fun k ↦ !(pick k))
  have h := cutPairTuple_separated a pick
  have hside₁ : comparisonSide (fun i (x y : IncreasingTuple X s) ↦ x i<y i) x y =
      D.val.property.choose := by
    ext k
    exact (comparisonSide_mem _ _ _ _).trans ((h.2 k).trans (cutPick_side D.val k))
  have hside₂ : comparisonSide (fun i (x y : IncreasingTuple X s) ↦ x i<y i) y x =
      (D.val.property.choose)ᶜ := by
    ext k
    rw [comparisonSide_mem,Finset.mem_compl,←cutPick_side]
    have hne := h.1.1 k
    constructor
    · intro hlt he
      exact (not_lt_of_gt hlt) ((h.2 k).mpr he)
    · intro hn
      exact lt_of_le_of_ne (le_of_not_gt (fun he=>hn ((h.2 k).mp he))) hne.symm
  refine ⟨s(x,y),h.1,D.val,D.property,?_⟩
  exact D.val.property.choose_spec.2.2.trans (by rw [comparisonCut,hside₁,hside₂])

theorem cutPairTuple_roundtrip {x y : IncreasingTuple X s} (h : Separated x y)
    (pick : Fin s → Bool) (hpat : ∀ k,x k<y k ↔ pick k=false) :
    cutPairTuple (cutSortedEntries h) pick=x ∧
    cutPairTuple (cutSortedEntries h) (fun k ↦ !(pick k))=y := by
  have hs (k : Fin s) (b : Bool) :
      cutSortedEntries h (pairedSlot k b)=if b then max (x k) (y k) else min (x k) (y k) :=
    cutPairedEntries_at_slot x y k b
  have hl (k : Fin s) (hf : pick k=false) : x k≤y k := ((hpat k).mpr hf).le
  have hg (k : Fin s) (ht : pick k=true) : y k≤x k := by
    apply le_of_not_gt
    intro h'
    have he := (hpat k).mp h'
    rw [ht] at he
    contradiction
  constructor
  · ext k
    change cutSortedEntries h (pairedSlot k (pick k))=x k
    rw [hs]
    cases hk : pick k with
    | false => simp [min_eq_left (hl k hk)]
    | true => simp [max_eq_left (hg k hk)]
  · ext k
    change cutSortedEntries h (pairedSlot k (!(pick k)))=y k
    rw [hs]
    cases hk : pick k with
    | false => simp [max_eq_right (hl k hk)]
    | true => simp [min_eq_right (hg k hk)]

private theorem cutPairTable_separated_swap {x y : IncreasingTuple X s} (h : Separated x y) :
    Separated y x := by
  exact ⟨fun i=>(h.1 i).symm,fun i j hij=>by
    simpa only [max_comm (y i) (x i),min_comm (y j) (x j)] using h.2 i j hij⟩

private theorem cutSortedEntries_swap {x y : IncreasingTuple X s} (h : Separated x y) :
    cutSortedEntries (cutPairTable_separated_swap h)=cutSortedEntries h := by
  ext j
  change cutPairedEntries y x j=cutPairedEntries x y j
  simp [cutPairedEntries,min_comm,max_comm]

/-- Every actual separated edge is recovered by its finite support and its cut.
The orientation is immaterial because these are actual unordered graph edges. -/
theorem cutTableEdge_roundtrip (hs : 1≤s) (B : CutFamily s)
    {x y : IncreasingTuple X s} (hsep : Separated x y) (h : (separatedCutGraph (X:=X) hs B).Adj x y)
    (D : {D // D∈B})
    (hD : D.val.val=comparisonCut (fun i (x y : IncreasingTuple X s) ↦ x i<y i) x y) :
    cutTableEdge hs B (cutEntrySet hsep) D=⟨s(x,y),h⟩ := by
  classical
  apply Subtype.ext
  let pick := cutPick D.val
  change s(cutPairTuple ((cutEntrySet hsep).val.orderEmbOfFin (cutEntrySet hsep).property) pick,
      cutPairTuple ((cutEntrySet hsep).val.orderEmbOfFin (cutEntrySet hsep).property) (fun k ↦ !(pick k))) =
    s(x,y)
  rw [cutEntrySet_sorted]
  let P := D.val.property.choose
  have hm : P∈D.val.val := by
    rw [D.val.property.choose_spec.2.2]
    simp [P]
  rw [hD] at hm
  rcases Finset.mem_insert.mp hm with hP|hP
  · have hp (k : Fin s) : x k<y k ↔ pick k=false := by
      have hh : k∈P ↔ pick k=false := (cutPick_side D.val k).symm
      rw [hP] at hh
      exact (comparisonSide_mem _ _ _ _).symm.trans hh
    obtain ⟨hx,hy⟩ := cutPairTuple_roundtrip hsep pick hp
    rw [hx,hy]
  · have hP' := Finset.mem_singleton.mp hP
    have hp (k : Fin s) : y k<x k ↔ pick k=false := by
      have hh : k∈P ↔ pick k=false := (cutPick_side D.val k).symm
      rw [hP'] at hh
      exact (comparisonSide_mem _ _ _ _).symm.trans hh
    obtain ⟨hy,hx⟩ := cutPairTuple_roundtrip (cutPairTable_separated_swap hsep) pick hp
    rw [cutSortedEntries_swap hsep] at hy hx
    rw [hy,hx]
    exact Sym2.eq_swap

/-- The actual unordered union of the two tuples' entries. -/
def cutPairSupport (x y : IncreasingTuple X s) : Finset X :=
  Finset.univ.map x.toEmbedding ∪ Finset.univ.map y.toEmbedding

theorem cutEntrySet_eq_support {x y : IncreasingTuple X s} (h : Separated x y) :
    (cutEntrySet h).val=cutPairSupport x y := by
  classical
  ext z
  change z∈Finset.univ.map (cutSortedEntries h).toEmbedding ↔ _
  simp only [cutPairSupport,Finset.mem_union,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    have hh : cutPairedEntries x y j=x (pairedCoordinate j) ∨
        cutPairedEntries x y j=y (pairedCoordinate j) := by
      unfold cutPairedEntries
      split
      · exact min_choice _ _
      · exact max_choice _ _
    exact hh.elim (fun h=>Or.inl ⟨_,h.symm⟩) (fun h=>Or.inr ⟨_,h.symm⟩)
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · by_cases hxy : x i≤y i
      · exact ⟨pairedSlot i false,(cutPairedEntries_at_slot x y i false).trans (min_eq_left hxy)⟩
      · exact ⟨pairedSlot i true,(cutPairedEntries_at_slot x y i true).trans (max_eq_left (le_of_not_ge hxy))⟩
    · by_cases hxy : x i≤y i
      · exact ⟨pairedSlot i true,(cutPairedEntries_at_slot x y i true).trans (max_eq_right hxy)⟩
      · exact ⟨pairedSlot i false,(cutPairedEntries_at_slot x y i false).trans (min_eq_right (le_of_not_ge hxy))⟩

theorem cutPairTuple_support (a : Fin (2*s) ↪o X) (pick : Fin s→Bool) :
    cutPairSupport (cutPairTuple a pick) (cutPairTuple a (fun i ↦ !(pick i))) =
      Finset.univ.map a.toEmbedding := by
  classical
  ext z
  simp only [cutPairSupport,Finset.mem_union,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨pairedSlot i (pick i),rfl⟩
    · exact ⟨pairedSlot i (!(pick i)),rfl⟩
  · rintro ⟨j,rfl⟩
    let i := pairedCoordinate j
    have hj : j=pairedSlot i false ∨ j=pairedSlot i true := by
      by_cases hEven : j.val%2=0
      · left
        apply Fin.ext
        change j.val=2*(j.val/2)+0
        omega
      · right
        apply Fin.ext
        change j.val=2*(j.val/2)+1
        omega
    rcases hj with hj|hj <;> cases hp : pick i
    · exact Or.inl ⟨i,by change a (pairedSlot i (pick i))=a j;rw [hp,hj]⟩
    · exact Or.inr ⟨i,by change a (pairedSlot i (!(pick i)))=a j;rw [hp,hj];rfl⟩
    · exact Or.inr ⟨i,by change a (pairedSlot i (!(pick i)))=a j;rw [hp,hj];rfl⟩
    · exact Or.inl ⟨i,by change a (pairedSlot i (pick i))=a j;rw [hp,hj]⟩

noncomputable def unorderedCutSupport : Sym2 (IncreasingTuple X s) → Finset X :=
  Sym2.lift ⟨cutPairSupport,fun x y↦Finset.union_comm (Finset.univ.map x.toEmbedding) (Finset.univ.map y.toEmbedding)⟩

/-- The actual table edge for a prescribed cut has exactly the chosen
support. Together with roundtrip this certifies the unique unordered
edge for that cut and support, as required by the source table. -/
theorem cutTableEdge_support (hs : 1≤s) (B : CutFamily s)
    (U : {U : Finset X // U.card=2*s}) (D : {D // D∈B}) :
    unorderedCutSupport (cutTableEdge hs B U D).val=U.val := by
  classical
  change cutPairSupport (cutPairTuple (U.val.orderEmbOfFin U.property) (cutPick D.val))
    (cutPairTuple (U.val.orderEmbOfFin U.property) (fun i ↦ !(cutPick D.val i)))=U.val
  rw [cutPairTuple_support]
  ext z
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  change z∈Set.range (U.val.orderEmbOfFin U.property) ↔ z∈U.val
  rw [Finset.range_orderEmbOfFin]
  rfl

theorem cutTableEdge_cut (hs : 1≤s) (B : CutFamily s)
    (U : {U : Finset X // U.card=2*s}) (D : {D // D∈B}) :
    sym2ComparisonCut (fun i (x y : IncreasingTuple X s)↦x i<y i)
      (cutTableEdge hs B U D).val=D.val.val := by
  classical
  let a := U.val.orderEmbOfFin U.property
  let pick := cutPick D.val
  let x := cutPairTuple a pick
  let y := cutPairTuple a (fun k ↦ !(pick k))
  change comparisonCut (fun i (x y : IncreasingTuple X s)↦x i<y i) x y=D.val.val
  have h := cutPairTuple_separated a pick
  have hside₁ : comparisonSide (fun i (x y : IncreasingTuple X s)↦x i<y i) x y =
      D.val.property.choose := by
    ext k
    exact (comparisonSide_mem _ _ _ _).trans ((h.2 k).trans (cutPick_side D.val k))
  have hside₂ : comparisonSide (fun i (x y : IncreasingTuple X s)↦x i<y i) y x =
      (D.val.property.choose)ᶜ := by
    ext k
    rw [comparisonSide_mem,Finset.mem_compl,←cutPick_side]
    exact ⟨fun hlt he=>(not_lt_of_gt hlt) ((h.2 k).mpr he),
      fun hn=>lt_of_le_of_ne (le_of_not_gt (fun he=>hn ((h.2 k).mp he))) (h.1.1 k).symm⟩
  rw [comparisonCut,hside₁,hside₂]
  exact D.val.property.choose_spec.2.2.symm

/-- A 2s-element support and a permitted cut specify exactly one genuine
unordered separated edge. -/
theorem cutTableEdge_exists_unique (hs : 1≤s) (B : CutFamily s)
    (U : {U : Finset X // U.card=2*s}) (D : {D // D∈B}) :
    ∃! e : (separatedCutGraph (X:=X) hs B).edgeSet,
      unorderedCutSupport e.val=U.val ∧
      sym2ComparisonCut (fun i (x y : IncreasingTuple X s)↦x i<y i) e.val=D.val.val := by
  refine ⟨cutTableEdge hs B U D,⟨cutTableEdge_support hs B U D,cutTableEdge_cut hs B U D⟩,?_⟩
  rintro ⟨e,he⟩ ⟨hU,hD⟩
  revert he hU hD
  refine e.inductionOn (fun x y he hU hD↦?_)
  have hsep : Separated x y := (show separatedCutAdj B x y from he).1
  have hEq : cutEntrySet hsep=U := by
    apply Subtype.ext
    rw [cutEntrySet_eq_support]
    exact hU
  have hRound := cutTableEdge_roundtrip hs B hsep he D hD.symm
  rw [hEq] at hRound
  exact hRound.symm

end PairTable
section Blocks

variable {r s : ℕ} {V : Type u} {G : SimpleGraph V} {A : CutFamily r} {B : CutFamily s}

/-- The order type of a chosen coordinate order, in the guest universe. -/
noncomputable def cutOrderType (rep : CutRepresentation G A) (i : Fin r) : Ordinal.{u} := by
  letI : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  exact Ordinal.type (rep.orders i)

/-- Actual ordinal position in that order. -/
noncomputable def cutOrderRank (rep : CutRepresentation G A) (i : Fin r) (x : V) : Ordinal.{u} := by
  letI : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  exact Ordinal.typein (rep.orders i) x

theorem cutOrderRank_lt_type (rep : CutRepresentation G A) (i : Fin r) (x : V) :
    cutOrderRank rep i x<cutOrderType rep i := by
  let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  exact Ordinal.typein_lt_type (rep.orders i) x

theorem cutOrderRank_lt_iff (rep : CutRepresentation G A) (i : Fin r) (x y : V) :
    cutOrderRank rep i x<cutOrderRank rep i y ↔ rep.orders i x y := by
  let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  exact Ordinal.typein_lt_typein (rep.orders i)

theorem cutOrderRank_injective (rep : CutRepresentation G A) (i : Fin r) :
    Function.Injective (cutOrderRank rep i) := by
  let _ : IsWellOrder V (rep.orders i) := rep.wellOrdered i
  exact Ordinal.typein_injective (rep.orders i)

/-- Place each guest vertex in the successive ordinal blocks, choosing
the guest order by the same admissible map in every host coordinate.
Every point is in the homogeneous range, and all pairs of distinct
vertices are separated, with the exact coordinate comparison. -/
theorem cutBlockCopy (hs : 1≤s) (rep : CutRepresentation G A) (φ : Fin s→Fin r)
    (hφ : CutAdmissible A B φ)
    (lam θ : Ordinal.{max u w})
    (hlam : ∀ i, Ordinal.lift.{w,u} (cutOrderType rep i)≤lam)
    (f : Set.Iio (lam*(s:Ordinal.{max u w})) ↪o Set.Iio θ) :
    ∃ e : WeakEmbedding G (separatedCutGraph (X:=Set.Iio θ) hs B),
      (∀ x y, x≠y → Separated (e.val x) (e.val y)) ∧
      (∀ x y i, e.val x i < e.val y i ↔ rep.orders (φ i) x y) ∧
      (∀ x i,e.val x i ∈ Set.range f) := by
  classical
  let δ (i : Fin s) (x : V) : Ordinal.{max u w} := Ordinal.lift.{w,u} (cutOrderRank rep (φ i) x)
  have hδ (i : Fin s) (x : V) : δ i x<lam :=
    (Ordinal.lift_lt.mpr (cutOrderRank_lt_type rep (φ i) x)).trans_le (hlam (φ i))
  let block (i : Fin s) (x : V) : Ordinal.{max u w} := lam*(i.val:Ordinal)+δ i x
  have upper (i : Fin s) (x : V) : block i x<lam*((i.val+1:ℕ):Ordinal.{max u w}) := by
    change lam*(i.val:Ordinal)+δ i x<_
    rw [Nat.cast_succ,mul_add_one]
    exact (add_lt_add_iff_left _).mpr (hδ i x)
  have bound (i : Fin s) (x : V) : block i x<lam*(s:Ordinal.{max u w}) :=
    (upper i x).trans_le (mul_le_mul_right (Nat.cast_le.mpr i.isLt) lam)
  let p (i : Fin s) (x : V) : Set.Iio θ := f ⟨block i x,bound i x⟩
  have cross (i j : Fin s) (x y : V) (hij : i<j) : p i x<p j y := by
    apply f.strictMono
    change block i x<block j y
    exact (upper i x).trans_le ((mul_le_mul_right
      (Nat.cast_le.mpr (show i.val+1≤j.val from hij)) lam).trans
        (show lam*(j.val:Ordinal)≤block j y from le_self_add))
  have compare (i : Fin s) (x y : V) : p i x<p i y ↔ rep.orders (φ i) x y := by
    change f _ < f _ ↔ _
    rw [f.lt_iff_lt]
    change lam*(i.val:Ordinal)+δ i x < lam*(i.val:Ordinal)+δ i y ↔ _
    rw [add_lt_add_iff_left]
    exact Ordinal.lift_lt.trans (cutOrderRank_lt_iff rep (φ i) x y)
  have pInjective (i : Fin s) : Function.Injective (p i) := by
    intro x y h
    have he : block i x=block i y := congrArg Subtype.val (f.injective h)
    have hd : δ i x=δ i y := add_left_cancel he
    exact cutOrderRank_injective rep (φ i) (Ordinal.lift_injective hd)
  let e (x : V) : IncreasingTuple (Set.Iio θ) s :=
    OrderEmbedding.ofStrictMono (fun i ↦ p i x) (fun i j hij ↦ cross i j x x hij)
  have separated (x y : V) (hne : x≠y) : Separated (e x) (e y) := by
    refine ⟨fun i h => hne (pInjective i h), ?_⟩
    intro i j hij
    have hlt : i<j := by change i.val<j.val;omega
    change max (p i x) (p i y)< min (p j x) (p j y)
    simp only [max_lt_iff,lt_min_iff]
    exact ⟨⟨cross i j x x hlt,cross i j y x hlt⟩,
      ⟨cross i j x y hlt,cross i j y y hlt⟩⟩
  have side (x y : V) : comparisonSide (fun i (x y : IncreasingTuple (Set.Iio θ) s) ↦ x i<y i) (e x) (e y) =
      coordinatePreimage φ (comparisonSide rep.orders x y) := by
    ext i
    rw [comparisonSide_mem]
    have hc := compare i x y
    exact hc.trans (by simp [coordinatePreimage,comparisonSide])
  let hom : G →g separatedCutGraph (X:=Set.Iio θ) hs B := ⟨e,by
    intro x y h
    obtain ⟨D,hD,hDcut⟩ := rep.realizes h
    obtain ⟨E,hE,hEcut⟩ := hφ D hD
    refine ⟨separated x y h.ne,E,hE,?_⟩
    rw [hEcut]
    simp [coordinateCutPullback,hDcut,comparisonCut,side]⟩
  refine ⟨⟨hom,?_⟩,separated,fun x y i=>compare i x y,?_⟩
  · intro x y h
    exact pInjective ⟨0,hs⟩ (congrArg (fun z : IncreasingTuple (Set.Iio θ) s => z ⟨0,hs⟩) h)
  · intro x i
    exact ⟨⟨block i x,bound i x⟩,rfl⟩

end Blocks

/-- Actual forcing host: the host is chosen before every edge colouring. -/
def CutForces {V : Type u} {s : ℕ} (G : SimpleGraph V) (B : CutFamily s)
    (Q : Type w) (d : ℕ) : Prop :=
  ∃ (W : Type v) (H : SimpleGraph W), InCutClass H B ∧
    ∀ color : EdgeColoring H Q, ∃ e : WeakEmbedding G H, WeakCopyUsesAtMost color e d

/-- Class version of the manuscript criterion with the guest and host
universes kept explicit. -/
def CutClassForces {r s : ℕ} (A : CutFamily r) (B : CutFamily s)
    (Q : Type w) (d : ℕ) : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), InCutClass G A →
    CutForces.{u,v,w} G B Q d

/-- The exact homogeneous-table interface needed from the ordinal
Erdős–Rado lemma. The lifted table lives in the common guest/colour
universe; no assumption of finite Q is used. -/
def CutTableHomogeneity {s : ℕ} (B : CutFamily s) (Q : Type w) : Prop :=
  ∀ gamma : Ordinal.{max u w}, ∃ theta : Ordinal.{max u w},
    ∀ color : {U : Finset (Set.Iio theta) // U.card=2*s} → ULift.{u} ({D // D∈B} → Q),
      ∃ f : Set.Iio gamma ↪o Set.Iio theta, ∃ q,
        ∀ (U : Finset (Set.Iio theta)) (hU : U.card=2*s),
          (↑U : Set (Set.Iio theta)) ⊆ Set.range f → color ⟨U,hU⟩=q

/-- The full source (iii)→(i) construction with precisely the homogeneous
ordinal-table statement as an explicit input, to be supplied by the
Erdős–Rado proof. -/
theorem cutForces_of_cutTableCondition_of_ER {r s d : ℕ} {A : CutFamily r} {B : CutFamily s}
    {V : Type u} {G : SimpleGraph V} {Q : Type w} (hs : 1≤s)
    (hER : CutTableHomogeneity.{u,w} B Q) (hG : InCutClass G A)
    (hTable : CutTableCondition A B Q d) :
    CutForces.{u,(max u w)+1,w} G B Q d := by
  classical
  obtain ⟨rep⟩ := hG
  let lam : Ordinal.{max u w} := max Ordinal.omega0
    (Ordinal.lift.{w,u} (Finset.univ.sup (cutOrderType rep)))
  have hlam (i : Fin r) : Ordinal.lift.{w,u} (cutOrderType rep i)≤lam :=
    (Ordinal.lift_le.mpr (Finset.le_sup (f:=cutOrderType rep) (Finset.mem_univ i))).trans
      (le_max_right _ _)
  let gamma := lam*(s:Ordinal.{max u w})
  obtain ⟨theta,hHomogeneous⟩ := hER gamma
  let H := separatedCutGraph (X:=Set.Iio theta) hs B
  refine ⟨IncreasingTuple (↥(Set.Iio theta)) s,H,separatedCutGraph_inCutClass hs B,?_⟩
  intro color
  let table (U : {U : Finset (Set.Iio theta) // U.card=2*s}) :
      ULift.{u} ({D // D∈B} → Q) :=
    ULift.up (fun E ↦ color (cutTableEdge hs B U E))
  obtain ⟨f,q,hHom⟩ := hHomogeneous table
  let c := q.down
  obtain ⟨φ,hφ,palette,hCard,hPalette⟩ := hTable c
  obtain ⟨copy,hSep,hCompare,hRange⟩ := cutBlockCopy hs rep φ hφ lam theta hlam f
  refine ⟨copy,palette,hCard,?_⟩
  rintro ⟨e,he⟩
  revert he
  refine e.inductionOn (fun x y he↦?_ )
  have hAdj : H.Adj (copy.val x) (copy.val y) := copy.val.map_adj he
  have hsep := hSep x y he.ne
  obtain ⟨D,hD,hDcut⟩ := rep.realizes he
  obtain ⟨E,hE,hEcut⟩ := hφ D hD
  have compSide (x y : V) :
      comparisonSide (fun i (a b : IncreasingTuple (↥(Set.Iio theta)) s)↦a i<b i)
        (copy.val x) (copy.val y) =
      coordinatePreimage φ (comparisonSide rep.orders x y) := by
    ext k
    rw [comparisonSide_mem,hCompare]
    simp [coordinatePreimage,comparisonSide]
  have hEactual : E.val =
      comparisonCut (fun i (a b : IncreasingTuple (↥(Set.Iio theta)) s)↦a i<b i)
        (copy.val x) (copy.val y) := by
    rw [hEcut]
    simp [coordinateCutPullback,hDcut,comparisonCut,compSide]
  let U := cutEntrySet hsep
  have hU : (↑U.val : Set (Set.Iio theta)) ⊆ Set.range f :=
    cutEntrySet_subset hsep _ (hRange x) (hRange y)
  have hEq := congrArg (fun l : ULift.{u} ({D // D∈B}→Q) ↦ l.down ⟨E,hE⟩)
    (hHom U.val U.property hU)
  change color (cutTableEdge hs B U ⟨E,hE⟩)=c ⟨E,hE⟩ at hEq
  rw [cutTableEdge_roundtrip hs B hsep hAdj ⟨E,hE⟩ hEactual] at hEq
  change color ⟨s(copy.val x,copy.val y),hAdj⟩∈palette
  rw [hEq]
  exact hPalette ⟨D,hD⟩ ⟨E,hE⟩ hEcut

/-- The table interface is discharged by the actual equal-target
Erdős–Rado theorem, with the entire finite cut-colour table as colour. -/
theorem cutTableHomogeneity_true {s : ℕ} (hs : 1≤s) (B : CutFamily s)
    (Q : Type w) [Nonempty Q] : CutTableHomogeneity.{u,w} B Q := by
  intro gamma
  exact erdosRado (2*s) (by omega) (ULift.{u} ({D // D∈B}→Q)) gamma

/-- Theorem 4(iii)→(i), for arbitrary sets of colours and any represented
guest graph, with the ordinal-separated host fixed before colouring. -/
theorem cutForces_of_cutTableCondition {r s d : ℕ} {A : CutFamily r} {B : CutFamily s}
    {V : Type u} {G : SimpleGraph V} {Q : Type w} [Nonempty Q] (hs : 1≤s)
    (hG : InCutClass G A) (hTable : CutTableCondition A B Q d) :
    CutForces.{u,(max u w)+1,w} G B Q d :=
  cutForces_of_cutTableCondition_of_ER hs (cutTableHomogeneity_true hs B Q) hG hTable

/-- Actual forcing passes to every weakly embedded subgraph of the guest. -/
theorem cutForces_of_weakEmbedding {s d : ℕ} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {B : CutFamily s}
    {Q : Type w} (f : WeakEmbedding G H)
    (hH : CutForces.{v,z,w} H B Q d) : CutForces.{u,z,w} G B Q d := by
  obtain ⟨Z,J,hJ,hForce⟩ := hH
  refine ⟨Z,J,hJ,?_⟩
  intro color
  obtain ⟨g,palette,hcard,hmem⟩ := hForce color
  let e : WeakEmbedding G J := ⟨g.val.comp f.val,g.property.comp f.property⟩
  refine ⟨e,palette,hcard,?_⟩
  intro edge
  have hh : weakCopyEdge e edge=weakCopyEdge g (weakCopyEdge f edge) := by
    apply Subtype.ext
    change Sym2.map (g.val ∘ f.val) edge.val=Sym2.map g.val (Sym2.map f.val edge.val)
    exact (Sym2.map_map edge.val).symm
  rw [hh]
  exact hmem _

/-- The single natural separated guest tests necessity in every host
universe. -/
theorem cutTableCondition_of_singleCutForces {r s d : ℕ} (hr : 1≤r)
    {A : CutFamily r} {B : CutFamily s} {Q : Type w}
    (h : CutForces.{0,v,w} (separatedCutGraph (X:=ℕ) hr A) B Q d) :
    CutTableCondition A B Q d := by
  obtain ⟨W,H,hH,hForce⟩ := h
  exact cutTableCondition_of_singleGuest hr H hH hForce

/-- The class condition implies the single test even if the guest
universe is not zero: lift the natural guest and restrict its copy. -/
theorem singleCutForces_of_cutClassForces {r s d : ℕ} (hr : 1≤r)
    {A : CutFamily r} {B : CutFamily s} {Q : Type w}
    (h : CutClassForces.{u,v,w} A B Q d) :
    CutForces.{0,v,w} (separatedCutGraph (X:=ℕ) hr A) B Q d := by
  let U := separatedCutGraph (X:=ℕ) hr A
  let V := ULift.{u} (IncreasingTuple ℕ r)
  let H : SimpleGraph V := U.comap ULift.down
  let down : WeakEmbedding H U := ⟨⟨ULift.down,fun h=>h⟩,ULift.down_injective⟩
  let up : WeakEmbedding U H := ⟨⟨ULift.up,fun h=>h⟩,ULift.up_injective⟩
  have hU : InCutClass U A := separatedCutGraph_inCutClass hr A
  exact cutForces_of_weakEmbedding up (h V H (inCutClass_of_weakEmbedding down hU))

/-- The exact finite criterion is equivalent to the class forcing condition. -/
theorem cutTableCondition_iff_cutClassForces {r s d : ℕ} (hr :1≤r) (hs :1≤s)
    {A : CutFamily r} {B : CutFamily s} {Q : Type w} [Nonempty Q] :
    CutTableCondition A B Q d ↔ CutClassForces.{u,(max u w)+1,w} A B Q d := by
  constructor
  · intro h V G hG
    exact cutForces_of_cutTableCondition hs hG h
  · intro h
    exact cutTableCondition_of_singleCutForces hr (singleCutForces_of_cutClassForces hr h)

/-- The single natural separated guest is equivalent to the same finite test. -/
theorem cutTableCondition_iff_singleCutForces {r s d : ℕ} (hr :1≤r) (hs :1≤s)
    {A : CutFamily r} {B : CutFamily s} {Q : Type w} [Nonempty Q] :
    CutTableCondition A B Q d ↔
      CutForces.{0,(max u w)+1,w} (separatedCutGraph (X:=ℕ) hr A) B Q d := by
  constructor
  · intro h
    exact singleCutForces_of_cutClassForces hr
      ((cutTableCondition_iff_cutClassForces.{u,w} hr hs).mp h)
  · exact cutTableCondition_of_singleCutForces hr

/-- A nonempty family of genuine cuts forces positive dimension. -/
theorem cutFamily_positive {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) : 1≤r := by
  obtain ⟨D,_⟩ := hA
  obtain ⟨P,hP,_,_⟩ := D.property
  obtain ⟨i,_⟩ := hP
  have := i.isLt
  omega

/-- Source-facing version of Theorem 4: both graph forcing statements
and the finite table condition are equivalent. The host universe is
one larger than the common guest/colour universe because ordinal
initial segments are represented by actual subtypes of ordinals. -/
theorem cutForcingCriterion {r s d : ℕ} {A : CutFamily r} {B : CutFamily s}
    {Q : Type w} [Nonempty Q] (hA : A.Nonempty) (hB : B.Nonempty) (_hd : 0<d) :
    let hr := cutFamily_positive hA
    (CutClassForces.{u,(max u w)+1,w} A B Q d ↔
      CutForces.{0,(max u w)+1,w} (separatedCutGraph (X:=ℕ) hr A) B Q d) ∧
    (CutForces.{0,(max u w)+1,w} (separatedCutGraph (X:=ℕ) hr A) B Q d ↔
      CutTableCondition A B Q d) := by
  intro hr
  let hs := cutFamily_positive hB
  have first := cutTableCondition_iff_cutClassForces.{u,w} (A:=A) (B:=B) (Q:=Q) (d:=d) hr hs
  have second := cutTableCondition_iff_singleCutForces.{u,w} (A:=A) (B:=B) (Q:=Q) (d:=d) hr hs
  exact ⟨first.symm.trans second,second.symm⟩

/-- Source-facing nonempty-family version of the class inclusion corollary. -/
theorem cutClassInclusion_iff_admissible_nonempty {r s : ℕ}
    {A : CutFamily r} {B : CutFamily s} (hA : A.Nonempty) (_hB : B.Nonempty) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G A → InCutClass G B) ↔
      ∃ φ : Fin s → Fin r,CutAdmissible A B φ :=
  cutClassInclusion_iff_admissible (cutFamily_positive hA)

end OrdinalGraphEmbeddings
