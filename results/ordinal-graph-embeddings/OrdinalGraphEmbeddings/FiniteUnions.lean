module
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! # Finite unions of disjoint nonempty blocks -/

public section

namespace OrdinalGraphEmbeddings

/-- The size-agnostic colour domain on a ground set of n points. -/
abbrev NonemptySubsets (n : ℕ) := {A : Finset (Fin n) // A.Nonempty}

/-- A family of nonempty pairwise disjoint subsets. -/
def DisjointNonemptyBlocks {n k : ℕ} (B : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, (B i).Nonempty) ∧ Pairwise (fun i j => Disjoint (B i) (B j))

/-- The union of a nonempty selection of nonempty blocks is nonempty. -/
theorem blockUnion_nonempty {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : DisjointNonemptyBlocks B) {I : Finset (Fin k)} (hI : I.Nonempty) :
    (I.biUnion B).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨x, hx⟩ := hB.1 i
  exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- Every q-colouring of the nonempty subsets of [n] has k monochromatic finite-union blocks. -/
def FiniteUnionsProperty (k q n : ℕ) : Prop :=
  ∀ color : NonemptySubsets n → Fin q,
    ∃ (B : Fin k → Finset (Fin n)) (hB : DisjointNonemptyBlocks B) (c : Fin q),
      ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        color ⟨I.biUnion B, blockUnion_nonempty hB hI⟩ = c

/-- A bigger ground set can restrict its colour to a copy of a smaller ground set. -/
theorem finiteUnionsProperty_mono {k q n N : ℕ} (hn : n ≤ N) :
    FiniteUnionsProperty k q n → FiniteUnionsProperty k q N := by
  classical
  intro h color
  let e : Fin n ↪ Fin N := Fin.castLEEmb hn
  let restrict (A : NonemptySubsets n) : Fin q :=
    color ⟨A.val.map e, A.property.map⟩
  obtain ⟨B,hB,c,hMono⟩ := h restrict
  let B' (i : Fin k) := (B i).map e
  have hB' : DisjointNonemptyBlocks B' := by
    refine ⟨fun i => (hB.1 i).map, ?_⟩
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',hyx⟩ := Finset.mem_map.mp hx
    obtain ⟨z,hz',hzx⟩ := Finset.mem_map.mp hy
    have hyz : y = z := e.injective (hyx.trans hzx.symm)
    subst z
    exact Finset.disjoint_left.mp (hB.2 hij) hy' hz'
  refine ⟨B',hB',c,fun I hI => ?_⟩
  have he : (I.biUnion B).map e = I.biUnion B' := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_map.mpr ⟨y,hy,rfl⟩⟩
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,rfl⟩
  have hm := hMono I hI
  have hArg : (⟨(I.biUnion B).map e,(blockUnion_nonempty hB hI).map⟩ : NonemptySubsets N) =
      ⟨I.biUnion B',blockUnion_nonempty hB' hI⟩ := Subtype.ext he
  simpa only [restrict, hArg] using hm

private structure NatBlocksOn {k : ℕ} (N : ℕ) (B : Fin k → Finset ℕ) : Prop where
  nonempty : ∀ i, (B i).Nonempty
  bounded : ∀ i, B i ⊆ Finset.range N
  disjoint : Pairwise (fun i j => Disjoint (B i) (B j))

private def earlier {t : ℕ} (I : Finset (Fin (t+1))) : Finset (Fin t) :=
  Finset.univ.filter (fun i => i.castSucc ∈ I)

private theorem earlier_mem {t : ℕ} {I : Finset (Fin (t+1))} {i : Fin t} :
    i ∈ earlier I ↔ i.castSucc ∈ I := by simp [earlier]

private theorem biUnion_last {t : ℕ} (I : Finset (Fin (t+1)))
    (L : Finset ℕ) (B : Fin t → Finset ℕ) :
    I.biUnion (Fin.lastCases L B) =
      (earlier I).biUnion B ∪ (if Fin.last t ∈ I then L else ∅) := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    revert hi hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hi hx
      exact Or.inr (by simpa only [ite_eq_left hi, Fin.lastCases_last] using hx)
    · intro hi hx
      exact Or.inl ⟨j, earlier_mem.mpr hi, by simpa only [Fin.lastCases_castSucc] using hx⟩
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i.castSucc, earlier_mem.mp hi, by simpa only [Fin.lastCases_castSucc] using hx⟩
    · by_cases hi : Fin.last t ∈ I
      · exact ⟨Fin.last t, hi, by simpa only [ite_eq_left hi, Fin.lastCases_last] using hx⟩
      · simp [hi] at hx

private theorem anchorCubes (t : ℕ) : ∀ q : ℕ, 0 < q →
    ∃ N : ℕ, ∀ color : Finset ℕ → Fin q,
      ∃ (A : Finset ℕ) (B : Fin t → Finset ℕ), A.Nonempty ∧ A ⊆ Finset.range N ∧
        NatBlocksOn N B ∧ (∀ i, Disjoint A (B i)) ∧ ∃ c : Fin q,
        ∀ I : Finset (Fin t), color (A ∪ I.biUnion B) = c := by
  classical
  induction t with
  | zero =>
    intro q _
    refine ⟨1, fun color => ?_⟩
    let B : Fin 0 → Finset ℕ := Fin.elim0
    refine ⟨{0}, B, by simp, by simp, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, (fun i => i.elim0),
      color {0}, ?_⟩
    intro I
    obtain rfl : I = ∅ := Subsingleton.elim _ _
    simp
  | succ t ih =>
    intro q hq
    let Q := Fin (q+1) → Fin q
    let q' := Fintype.card Q
    let e : Q ≃ Fin q' := Fintype.equivFin Q
    have hq' : 0 < q' := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hq⟩⟩
    obtain ⟨N, hN⟩ := ih q' hq'
    refine ⟨N+q, fun color => ?_⟩
    let pre (j : Fin (q+1)) : Finset ℕ := Finset.Ico N (N+j.val)
    let vector (X : Finset ℕ) : Q := fun j => color (X ∪ pre j)
    obtain ⟨A, B, hA, hAN, hB, hDisjoint, c, hMono⟩ := hN (fun X => e (vector X))
    let v := e.symm c
    have colorVector (I : Finset (Fin t)) : vector (A ∪ I.biUnion B) = v := by
      exact e.injective (by simpa only [v, Equiv.apply_symm_apply] using hMono I)
    obtain ⟨a, b, hab, hev⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp)
    have existsOrdered : ∃ a b : Fin (q+1), a < b ∧ v a = v b := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a,b,h,hev⟩
      · exact ⟨b,a,h,hev.symm⟩
    obtain ⟨a,b,hab',hv⟩ := existsOrdered
    have habN : a.val < b.val := hab'
    have hbN : b.val ≤ q := by omega
    let L := Finset.Ico (N+a.val) (N+b.val)
    have hL : L.Nonempty := ⟨N+a.val, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let B' : Fin (t+1) → Finset ℕ := Fin.lastCases L B
    have memberBound {x : ℕ} {j : Fin (q+1)} (hx : x ∈ pre j) : N ≤ x ∧ x < N+j.val :=
      Finset.mem_Ico.mp hx
    have Lbound {x : ℕ} (hx : x ∈ L) : N+a.val ≤ x ∧ x < N+b.val :=
      Finset.mem_Ico.mp hx
    have hALeft (j : Fin (q+1)) : A ∪ pre j ⊆ Finset.range (N+q) := by
      intro x hx
      apply Finset.mem_range.mpr
      rcases Finset.mem_union.mp hx with h | h
      · have hh := Finset.mem_range.mp (hAN h)
        omega
      · have hh := (memberBound h).2
        have hj : j.val ≤ q := by omega
        omega
    have holdL (i : Fin t) : Disjoint (B i) L := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have := Finset.mem_range.mp (hB.bounded i hx)
      have := (Lbound hy).1
      omega
    have hprefixL : Disjoint (A ∪ pre a) L := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have := (Lbound hy).1
      rcases Finset.mem_union.mp hx with h | h
      · have := Finset.mem_range.mp (hAN h)
        omega
      · have := (memberBound h).2
        omega
    have hALold (i : Fin t) : Disjoint (A ∪ pre a) (B i) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.disjoint_left.mp (hDisjoint i) h hy
      · have := (memberBound h).1
        have := Finset.mem_range.mp (hB.bounded i hy)
        omega
    have hprefixSplit : pre a ∪ L = pre b := by
      ext x
      simp only [pre,L,Finset.mem_union,Finset.mem_Ico]
      omega
    refine ⟨A ∪ pre a, B', ?_, hALeft a, ⟨?_, ?_, ?_⟩, ?_, v a, ?_⟩
    · exact hA.mono (Finset.subset_union_left)
    · refine Fin.lastCases ?_ (fun i => ?_)
      · simpa [B'] using hL
      · simpa [B'] using hB.nonempty i
    · refine Fin.lastCases ?_ (fun i => ?_)
      · intro x hx
        have hx' : x ∈ L := by simpa [B'] using hx
        have := (Lbound hx').2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx
        have hx' : x ∈ B i := by simpa [B'] using hx
        have := Finset.mem_range.mp (hB.bounded i hx')
        exact Finset.mem_range.mpr (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · intro _
          simpa [B'] using (holdL j).symm
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · intro _
          simpa [B'] using holdL i
        · intro hij
          have hne : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
          simpa [B'] using hB.disjoint hne
    · refine Fin.lastCases ?_ (fun i => ?_)
      · simpa [B'] using hprefixL
      · simpa [B'] using hALold i
    · intro I
      have he := biUnion_last I L B
      change color ((A ∪ pre a) ∪ I.biUnion (Fin.lastCases L B)) = v a
      rw [he]
      by_cases hLast : Fin.last t ∈ I
      · rw [ite_eq_left hLast]
        have hSet : (A ∪ pre a) ∪ ((earlier I).biUnion B ∪ L) =
            (A ∪ (earlier I).biUnion B) ∪ pre b := by
          rw [← hprefixSplit]
          ac_rfl
        rw [hSet, hv]
        exact congrFun (colorVector (earlier I)) b
      · rw [ite_eq_right hLast, Finset.union_empty]
        have hSet : (A ∪ pre a) ∪ (earlier I).biUnion B =
            (A ∪ (earlier I).biUnion B) ∪ pre a := by ac_rfl
        rw [hSet]
        exact congrFun (colorVector (earlier I)) a


private def later {m : ℕ} (I : Finset (Fin (m+1))) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j.succ ∈ I)

private theorem later_mem {m : ℕ} {I : Finset (Fin (m+1))} {i : Fin m} :
    i ∈ later I ↔ i.succ ∈ I := by simp [later]

private theorem biUnion_first {m : ℕ} (I : Finset (Fin (m+1)))
    (A : Finset ℕ) (B : Fin m → Finset ℕ) :
    I.biUnion (Fin.cases A B) = (if (0 : Fin (m+1)) ∈ I then A else ∅) ∪ (later I).biUnion B := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    revert hi hx
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi hx
      exact Or.inl (by simpa only [ite_eq_left hi, Fin.cases_zero] using hx)
    · intro hi hx
      exact Or.inr ⟨j, later_mem.mpr hi, by simpa only [Fin.cases_succ] using hx⟩
  · rintro (hx | ⟨i, hi, hx⟩)
    · by_cases h0 : (0 : Fin (m+1)) ∈ I
      · exact ⟨0, h0, by simpa only [ite_eq_left h0, Fin.cases_zero] using hx⟩
      · simp [h0] at hx
    · exact ⟨i.succ, later_mem.mp hi, by simpa only [Fin.cases_succ] using hx⟩

private def indexSet (N : ℕ) (I : Finset ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => i.val ∈ I)

private theorem indexSet_mem {N : ℕ} {I : Finset ℕ} {i : Fin N} :
    i ∈ indexSet N I ↔ i.val ∈ I := by simp [indexSet]

private def joinBlocks {N : ℕ} (B : Fin N → Finset ℕ) (I : Finset ℕ) : Finset ℕ :=
  (indexSet N I).biUnion B

private theorem joinBlocks_mem {N : ℕ} {B : Fin N → Finset ℕ} {I : Finset ℕ} {x : ℕ} :
    x ∈ joinBlocks B I ↔ ∃ i : Fin N, i.val ∈ I ∧ x ∈ B i := by
  simp only [joinBlocks, Finset.mem_biUnion, indexSet_mem]

private theorem biUnion_joinBlocks {N m : ℕ} (B : Fin N → Finset ℕ) (D : Fin m → Finset ℕ)
    (J : Finset (Fin m)) : J.biUnion (fun j => joinBlocks B (D j)) = joinBlocks B (J.biUnion D) := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi,hxi⟩ := joinBlocks_mem.mp hx
    exact joinBlocks_mem.mpr ⟨i,Finset.mem_biUnion.mpr ⟨j,hj,hi⟩,hxi⟩
  · intro h
    obtain ⟨i,hi,hxi⟩ := joinBlocks_mem.mp h
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨j,hj,joinBlocks_mem.mpr ⟨i,hij,hxi⟩⟩

private theorem joinedBlocksOn {N t k : ℕ} {B : Fin t → Finset ℕ} {D : Fin k → Finset ℕ}
    (hB : NatBlocksOn N B) (hD : NatBlocksOn t D) :
    NatBlocksOn N (fun i => joinBlocks B (D i)) := by
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hD.nonempty i
    let j' : Fin t := ⟨j,Finset.mem_range.mp (hD.bounded i hj)⟩
    obtain ⟨x,hx⟩ := hB.nonempty j'
    exact ⟨x,joinBlocks_mem.mpr ⟨j',hj,hx⟩⟩
  · intro i x hx
    obtain ⟨j,_,h⟩ := joinBlocks_mem.mp hx
    exact hB.bounded j h
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,hl,hxl⟩ := joinBlocks_mem.mp hx
    obtain ⟨p,hp,hxp⟩ := joinBlocks_mem.mp hy
    by_cases h : l = p
    · subst p
      exact Finset.disjoint_left.mp (hD.disjoint hij) hl hp
    · exact Finset.disjoint_left.mp (hB.disjoint h) hxl hxp

private theorem firstSelected (m : ℕ) : ∀ q : ℕ, 0 < q →
    ∃ N : ℕ, ∀ color : Finset ℕ → Fin q, ∃ B : Fin m → Finset ℕ, NatBlocksOn N B ∧
      ∀ (I : Finset (Fin m)) (i : Fin m), i ∈ I → (∀ j ∈ I, i ≤ j) →
        color (I.biUnion B) = color (B i) := by
  classical
  induction m with
  | zero =>
    intro q _
    exact ⟨0, fun _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ i => i.elim0⟩⟩
  | succ m ih =>
    intro q hq
    obtain ⟨t, ht⟩ := ih q hq
    obtain ⟨N, hN⟩ := anchorCubes t q hq
    refine ⟨N,fun color => ?_⟩
    obtain ⟨A,B,hA,hAb,hB,hAB,c,hAnchor⟩ := hN color
    let color' (I : Finset ℕ) := color (joinBlocks B I)
    obtain ⟨D,hD,hDcolor⟩ := ht color'
    let E (i : Fin m) := joinBlocks B (D i)
    have hE : NatBlocksOn N E := joinedBlocksOn hB hD
    have hAE (j : Fin m) : Disjoint A (E j) := by
      apply Finset.disjoint_left.mpr
      intro x hx hE'
      obtain ⟨l,_,hl⟩ := joinBlocks_mem.mp hE'
      exact Finset.disjoint_left.mp (hAB l) hx hl
    refine ⟨Fin.cases A E,⟨?_,?_,?_⟩,?_⟩
    · exact Fin.cases hA hE.nonempty
    · exact Fin.cases hAb hE.bounded
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · intro _
          exact hAE j
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          exact (hAE i).symm
        · intro h
          exact hE.disjoint (fun he => h (congrArg Fin.succ he))
    · intro I i hi hmin
      rw [biUnion_first]
      by_cases h0 : (0 : Fin (m+1)) ∈ I
      · have hi0 : i = 0 := le_antisymm (hmin 0 h0) (Fin.zero_le i)
        subst i
        rw [ite_eq_left h0]
        change color (A ∪ (later I).biUnion (fun j => joinBlocks B (D j))) = color A
        rw [biUnion_joinBlocks]
        exact (hAnchor _).trans (by simpa using (hAnchor ∅).symm)
      · have hne : i ≠ 0 := fun hi0 => h0 (hi0 ▸ hi)
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne
        rw [ite_eq_right h0, Finset.empty_union]
        change color ((later I).biUnion (fun j => joinBlocks B (D j))) = color (joinBlocks B (D j))
        rw [biUnion_joinBlocks]
        exact hDcolor (later I) j (later_mem.mpr hi) (fun l hl =>
          Fin.succ_le_succ_iff.mp (hmin l.succ (later_mem.mp hl)))


/-- Every positive block count and finite positive palette has a finite-unions number. -/
theorem finiteUnionsProperty_exists (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ n : ℕ, FiniteUnionsProperty k q n := by
  classical
  let m := q * (k-1) + 1
  obtain ⟨N,hN⟩ := firstSelected m q hq
  refine ⟨N,fun color => ?_⟩
  let showColor (A : Finset ℕ) : Fin q :=
    if h : (indexSet N A).Nonempty then color ⟨indexSet N A,h⟩ else ⟨0,hq⟩
  obtain ⟨B,hB,hFirst⟩ := hN showColor
  let cB (i : Fin m) := showColor (B i)
  have hpigeons : Fintype.card (Fin q) * (k-1) < Fintype.card (Fin m) := by
    simp [m]
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card cB hpigeons
  let fiber := Finset.univ.filter (fun i : Fin m => cB i = c)
  have hfib : k ≤ fiber.card := by
    have h : k - 1 < fiber.card := hc
    omega
  obtain ⟨picked,hSub,hCard⟩ := Finset.exists_subset_card_eq hfib
  let select : Fin k ↪ Fin m :=
    (Finset.equivFinOfCardEq hCard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hSelect (i : Fin k) : cB (select i) = c :=
    (Finset.mem_filter.mp (hSub ((Finset.equivFinOfCardEq hCard).symm i).property)).2
  let D (i : Fin k) := indexSet N (B (select i))
  have hBlocks : DisjointNonemptyBlocks D := by
    refine ⟨?_,?_⟩
    · intro i
      obtain ⟨x,hx⟩ := hB.nonempty (select i)
      let x' : Fin N := ⟨x,Finset.mem_range.mp (hB.bounded _ hx)⟩
      exact ⟨x',indexSet_mem.mpr hx⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp (hB.disjoint (fun h => hij (select.injective h)))
        (indexSet_mem.mp hx) (indexSet_mem.mp hy)
  refine ⟨D,hBlocks,c,fun I hI => ?_⟩
  let J := I.map select
  have hJ : J.Nonempty := hI.map
  let j := J.min' hJ
  have hj := Finset.min'_mem J hJ
  obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hj
  have hshade : showColor (B j) = c := by
    change select i = j at hij
    rw [← hij]
    exact hSelect i
  have hRaw : showColor (J.biUnion B) = c :=
    (hFirst J j hj (fun l hl => Finset.min'_le J l hl)).trans hshade
  have hUnion : indexSet N (J.biUnion B) = I.biUnion D := by
    ext x
    rw [indexSet_mem]
    constructor
    · intro hx
      obtain ⟨l,hl,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hl
      exact Finset.mem_biUnion.mpr ⟨u,hu,indexSet_mem.mpr hx⟩
    · intro hx
      obtain ⟨u,hu,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨select u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,indexSet_mem.mp hx⟩
  have hNonempty : (indexSet N (J.biUnion B)).Nonempty := hUnion.symm ▸ blockUnion_nonempty hBlocks hI
  have harg :
      (⟨indexSet N (J.biUnion B), hNonempty⟩ : NonemptySubsets N) =
        ⟨I.biUnion D,blockUnion_nonempty hBlocks hI⟩ := Subtype.ext hUnion
  simpa only [showColor, dite_eq_left hNonempty, harg] using hRaw

/-- The least size of the ground set with the finite-unions property. -/
noncomputable def finiteUnionsNumber (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : ℕ := by
  classical
  exact Nat.find (finiteUnionsProperty_exists k q hk hq)

/-- The exact threshold property characterized by the least finite-unions number. -/
theorem finiteUnionsProperty_iff (k q n : ℕ) (hk : 0 < k) (hq : 0 < q) :
    FiniteUnionsProperty k q n ↔ finiteUnionsNumber k q hk hq ≤ n := by
  classical
  constructor
  · intro h
    exact Nat.find_min' (finiteUnionsProperty_exists k q hk hq) h
  · intro h
    exact finiteUnionsProperty_mono h (Nat.find_spec (finiteUnionsProperty_exists k q hk hq))

/-- The size colouring on four points prevents two blocks and their union from agreeing. -/
theorem not_finiteUnionsProperty_two_two_four : ¬ FiniteUnionsProperty 2 2 4 := by
  classical
  intro h
  let paint (n : ℕ) : Fin 2 := if n = 1 ∨ n = 4 then 0 else 1
  let color (A : NonemptySubsets 4) := paint A.val.card
  obtain ⟨B,hB,c,hMono⟩ := h color
  have h0 : paint (B 0).card = c := by
    simpa only [color, Finset.singleton_biUnion] using hMono {0} (by simp)
  have h1 : paint (B 1).card = c := by
    simpa only [color, Finset.singleton_biUnion] using hMono {1} (by simp)
  have hd : Disjoint (B 0) (B 1) := hB.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hU : paint ((B 0).card + (B 1).card) = c := by
    simpa only [color, Finset.univ_fin2, Finset.biUnion_insert, Finset.singleton_biUnion,
      Finset.card_union_of_disjoint hd] using hMono Finset.univ (by simp)
  have hP0 : 0 < (B 0).card := Finset.card_pos.mpr (hB.1 0)
  have hP1 : 0 < (B 1).card := Finset.card_pos.mpr (hB.1 1)
  have hUpper : (B 0).card + (B 1).card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (B 0 ∪ B 1))
  have ha1 := h0.trans h1.symm
  have haU := h0.trans hU.symm
  by_cases ha : (B 0).card = 1 ∨ (B 0).card = 4 <;>
    by_cases hb : (B 1).card = 1 ∨ (B 1).card = 4 <;>
    by_cases hab : (B 0).card + (B 1).card = 1 ∨ (B 0).card + (B 1).card = 4 <;>
    simp [paint,ha,hb,hab] at ha1 haU <;> omega

private theorem triangleSix (f : Fin 6 → Fin 6 → Fin 2) :
    ∃ a b c : Fin 6, a < b ∧ b < c ∧ f a b = f b c ∧ f b c = f a c := by
  classical
  let g (i : Fin 5) := f 0 i.succ
  have hp : Fintype.card (Fin 2) * 2 < Fintype.card (Fin 5) := by decide
  obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hp
  let V := Finset.univ.filter (fun i : Fin 5 => g i = z)
  have hV : 2 < V.card := hz
  let e := V.orderEmbOfFin rfl
  let a := e ⟨0,by omega⟩
  let b := e ⟨1,by omega⟩
  let c := e ⟨2,by omega⟩
  have hab : a < b := e.strictMono (by change 0 < 1; omega)
  have hbc : b < c := e.strictMono (by change 1 < 2; omega)
  have ha0 : f 0 a.succ = z := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl _)).2
  have hb0 : f 0 b.succ = z := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl _)).2
  have hc0 : f 0 c.succ = z := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl _)).2
  have haPos : (0 : Fin 6) < a.succ := Fin.succ_pos _
  have hbPos : (0 : Fin 6) < b.succ := Fin.succ_pos _
  have habS : a.succ < b.succ := Fin.succ_lt_succ_iff.mpr hab
  have hbcS : b.succ < c.succ := Fin.succ_lt_succ_iff.mpr hbc
  by_cases habC : f a.succ b.succ = z
  · exact ⟨0,a.succ,b.succ,haPos,habS,ha0.trans habC.symm,habC.trans hb0.symm⟩
  by_cases hacC : f a.succ c.succ = z
  · exact ⟨0,a.succ,c.succ,haPos,habS.trans hbcS,ha0.trans hacC.symm,hacC.trans hc0.symm⟩
  by_cases hbcC : f b.succ c.succ = z
  · exact ⟨0,b.succ,c.succ,hbPos,hbcS,hb0.trans hbcC.symm,hbcC.trans hc0.symm⟩
  have other {p q : Fin 2} (hp : p ≠ z) (hq : q ≠ z) : p = q := by
    apply Fin.ext
    have hp' : p.val ≠ z.val := fun h => hp (Fin.ext h)
    have hq' : q.val ≠ z.val := fun h => hq (Fin.ext h)
    have hpl := p.isLt
    have hql := q.isLt
    have hzl := z.isLt
    omega
  exact ⟨a.succ,b.succ,c.succ,habS,hbcS,other habC hbcC,other hbcC hacC⟩

private def edgeInterval (i j : Fin 6) : Finset (Fin 5) :=
  Finset.univ.filter (fun k => i.val ≤ k.val ∧ k.val < j.val)

private theorem mem_edgeInterval {i j : Fin 6} {k : Fin 5} :
    k ∈ edgeInterval i j ↔ i.val ≤ k.val ∧ k.val < j.val := by simp [edgeInterval]

private theorem edgeInterval_nonempty {i j : Fin 6} (h : i < j) :
    (edgeInterval i j).Nonempty := by
  have hij : i.val < j.val := h
  let k : Fin 5 := ⟨i.val, by omega⟩
  exact ⟨k,mem_edgeInterval.mpr ⟨le_rfl,hij⟩⟩

private theorem edgeIntervals_union {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    edgeInterval i j ∪ edgeInterval j k = edgeInterval i k := by
  ext x
  have h₁ : i.val < j.val := hij
  have h₂ : j.val < k.val := hjk
  simp only [Finset.mem_union,mem_edgeInterval]
  omega

private theorem edgeIntervals_disjoint (i j k : Fin 6) :
    Disjoint (edgeInterval i j) (edgeInterval j k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (mem_edgeInterval.mp hy).1) (mem_edgeInterval.mp hx).2

/-- A monochromatic triangle in the interval colouring gives the finite-unions property on five points. -/
theorem finiteUnionsProperty_two_two_five : FiniteUnionsProperty 2 2 5 := by
  classical
  intro color
  let edge (i j : Fin 6) : Fin 2 :=
    if h : (edgeInterval i j).Nonempty then color ⟨edgeInterval i j,h⟩ else 0
  obtain ⟨i,j,k,hij,hjk,hFirst,hSecond⟩ := triangleSix edge
  let A := edgeInterval i j
  let B := edgeInterval j k
  let D : Fin 2 → Finset (Fin 5) := Fin.cases A (fun _ : Fin 1 => B)
  let c := edge i j
  have hA : A.Nonempty := edgeInterval_nonempty hij
  have hB : B.Nonempty := edgeInterval_nonempty hjk
  have hD : DisjointNonemptyBlocks D := by
    refine ⟨?_,?_⟩
    · intro l
      fin_cases l <;> first | exact hA | exact hB
    · intro l m hlm
      fin_cases l <;> fin_cases m <;>
        first | contradiction | exact edgeIntervals_disjoint i j k | exact (edgeIntervals_disjoint i j k).symm
  refine ⟨D,hD,c,?_⟩
  intro I hI
  have hAcol : color ⟨A,hA⟩ = c := by simp [c,edge,A,hA]
  have hBcol : color ⟨B,hB⟩ = c := by
    have h : edge j k = c := hFirst.symm
    simpa only [edge, dite_eq_left (edgeInterval_nonempty hjk)] using h
  have hUcol : color ⟨edgeInterval i k,edgeInterval_nonempty (hij.trans hjk)⟩ = c := by
    have h : edge i k = c := (hFirst.trans hSecond).symm
    simpa only [edge, dite_eq_left (edgeInterval_nonempty (hij.trans hjk))] using h
  have allCases : I = {0} ∨ I = {1} ∨ I = Finset.univ := by
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · right; right
      ext t
      fin_cases t <;> simp_all
    · left
      ext t
      fin_cases t <;> simp_all
    · right; left
      ext t
      fin_cases t <;> simp_all
    · obtain ⟨x,hx⟩ := hI
      fin_cases x <;> contradiction
  rcases allCases with rfl | rfl | rfl
  · simpa only [Finset.singleton_biUnion,D,Fin.cases_zero] using hAcol
  · have hSet : (D 1) = B := rfl
    simpa only [Finset.singleton_biUnion,hSet] using hBcol
  · have hSet : (Finset.univ : Finset (Fin 2)).biUnion D = edgeInterval i k := by
      rw [Finset.univ_fin2, Finset.biUnion_insert, Finset.singleton_biUnion]
      exact edgeIntervals_union hij hjk
    have hArg :
        (⟨(Finset.univ : Finset (Fin 2)).biUnion D, blockUnion_nonempty hD hI⟩ : NonemptySubsets 5) =
          ⟨edgeInterval i k, edgeInterval_nonempty (hij.trans hjk)⟩ := Subtype.ext hSet
    rw [hArg]
    exact hUcol

/-- The manuscript's exact finite-unions value for two blocks and two colours. -/
theorem finiteUnionsNumber_two_two : finiteUnionsNumber 2 2 (by decide) (by decide) = 5 := by
  have hle : finiteUnionsNumber 2 2 (by decide) (by decide) ≤ 5 :=
    (finiteUnionsProperty_iff 2 2 5 (by decide) (by decide)).mp finiteUnionsProperty_two_two_five
  have hnot : ¬ finiteUnionsNumber 2 2 (by decide) (by decide) ≤ 4 := fun h =>
    not_finiteUnionsProperty_two_two_four
      ((finiteUnionsProperty_iff 2 2 4 (by decide) (by decide)).mpr h)
  omega

end OrdinalGraphEmbeddings
