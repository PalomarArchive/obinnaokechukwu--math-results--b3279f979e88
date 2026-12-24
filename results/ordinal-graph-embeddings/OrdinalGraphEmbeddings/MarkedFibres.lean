module
public import OrdinalGraphEmbeddings.FiniteUnions
public import Mathlib.Data.Fin.Embedding
import all OrdinalGraphEmbeddings.FiniteUnions

/-! # The finite marked-fibre correspondence -/

public section

namespace OrdinalGraphEmbeddings

/-- View the pullback of a guest side in the host with its last coordinate removed. -/
def unmarkedPullback {n k : ℕ} (φ : Fin (n+1) → Fin (k+1))
    (P : Finset (Fin (k+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => φ i.castSucc ∈ P)

/-- An onto map pulls back a nonempty side avoiding its marked image to a nonempty side. -/
theorem unmarkedPullback_nonempty {n k : ℕ} {φ : Fin (n+1) → Fin (k+1)}
    (hφ : Function.Surjective φ) {P : Finset (Fin (k+1))}
    (hP : P.Nonempty) (hmark : φ (Fin.last n) ∉ P) :
    (unmarkedPullback φ P).Nonempty := by
  obtain ⟨y,hy⟩ := hP
  obtain ⟨x,hx⟩ := hφ y
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i,rfl⟩ | rfl
  · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm ▸ hy⟩⟩
  · exact False.elim (hmark (hx.symm ▸ hy))

/-- The side selected by several unmarked guest coordinates pulls back to the union of their fibres. -/
theorem unmarkedPullback_image_eq_union {n k : ℕ} (φ : Fin (n+1) → Fin (k+1))
    (I : Finset (Fin k)) :
    unmarkedPullback φ (I.map ((φ (Fin.last n)).succAboveEmb)) =
      I.biUnion (fun i => unmarkedPullback φ {(φ (Fin.last n)).succAbove i}) := by
  classical
  ext x
  simp only [unmarkedPullback,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,Finset.mem_biUnion,Fin.coe_succAboveEmb,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,he.symm⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,he.symm⟩

/-- The finite homogeneous-cut test after removing the marked host coordinate. -/
def MarkedFiberProperty (k q n : ℕ) : Prop :=
  ∀ color : NonemptySubsets n → Fin q,
    ∃ (φ : Fin (n+1) → Fin (k+1)) (hφ : Function.Surjective φ) (c : Fin q),
      ∀ (P : Finset (Fin (k+1))) (hP : P.Nonempty) (hmark : φ (Fin.last n) ∉ P),
        color ⟨unmarkedPullback φ P, unmarkedPullback_nonempty hφ hP hmark⟩ = c

/-- The finite homogeneous marked-fibre test is exactly the finite-unions property. -/
theorem markedFiberProperty_iff_finiteUnionsProperty (k q n : ℕ) :
    MarkedFiberProperty k q n ↔ FiniteUnionsProperty k q n := by
  classical
  constructor
  · intro h color
    obtain ⟨φ,hφ,c,hColor⟩ := h color
    let p := φ (Fin.last n)
    let B (i : Fin k) := unmarkedPullback φ {p.succAbove i}
    have hB : DisjointNonemptyBlocks B := by
      constructor
      · intro i
        apply unmarkedPullback_nonempty hφ (by simp)
        change p ∉ ({p.succAbove i} : Finset (Fin (k+1)))
        exact fun hp => Fin.ne_succAbove p i (Finset.mem_singleton.mp hp)
      · intro i j hij
        apply Finset.disjoint_left.mpr
        intro x hxi hxj
        have hi : φ x.castSucc = p.succAbove i :=
          Finset.mem_singleton.mp (Finset.mem_filter.mp hxi).2
        have hj : φ x.castSucc = p.succAbove j :=
          Finset.mem_singleton.mp (Finset.mem_filter.mp hxj).2
        exact hij (Fin.succAbove_right_injective (hi.symm.trans hj))
    refine ⟨B,hB,c,?_⟩
    intro I hI
    let P := I.map p.succAboveEmb
    have hP : P.Nonempty := hI.map
    have hmark : φ (Fin.last n) ∉ P := by
      intro hp
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hp
      exact Fin.succAbove_ne p i hi
    have hUnion := unmarkedPullback_image_eq_union φ I
    have hArg :
        (⟨unmarkedPullback φ P,unmarkedPullback_nonempty hφ hP hmark⟩ : NonemptySubsets n) =
          ⟨I.biUnion B,blockUnion_nonempty hB hI⟩ :=
      Subtype.ext hUnion
    exact hArg ▸ hColor P hP hmark
  · intro h color
    obtain ⟨B,hB,c,hColor⟩ := h color
    let assign (x : Fin n) : Fin (k+1) :=
      if hx : ∃ i : Fin k, x ∈ B i then (Classical.choose hx).castSucc else Fin.last k
    let φ : Fin (n+1) → Fin (k+1) := Fin.lastCases (Fin.last k) assign
    have hLast : φ (Fin.last n) = Fin.last k := by simp [φ]
    have hAssign {x : Fin n} {i : Fin k} (hx : x ∈ B i) : φ x.castSucc = i.castSucc := by
      have hsome : ∃ j : Fin k, x ∈ B j := ⟨i,hx⟩
      have hchoose : Classical.choose hsome = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB.2 hne) (Classical.choose_spec hsome) hx
      simp only [φ,Fin.lastCases_castSucc,assign,dite_eq_left hsome,hchoose]
    have hAssignLast {x : Fin n} (hx : ¬ ∃ i : Fin k, x ∈ B i) :
        φ x.castSucc = Fin.last k := by
      simp only [φ,Fin.lastCases_castSucc,assign,dite_eq_right hx]
    have hOnto : Function.Surjective φ := by
      intro y
      rcases Fin.eq_castSucc_or_eq_last y with ⟨i,rfl⟩ | rfl
      · obtain ⟨x,hx⟩ := hB.1 i
        exact ⟨x.castSucc,hAssign hx⟩
      · exact ⟨Fin.last n,hLast⟩
    refine ⟨φ,hOnto,c,?_⟩
    intro P hP hmark
    have hMarkLast : Fin.last k ∉ P := by simpa only [hLast] using hmark
    let I : Finset (Fin k) := Finset.univ.filter (fun i => i.castSucc ∈ P)
    have hI : I.Nonempty := by
      obtain ⟨y,hy⟩ := hP
      rcases Fin.eq_castSucc_or_eq_last y with ⟨i,rfl⟩ | rfl
      · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
      · exact False.elim (hMarkLast hy)
    have hUnion : unmarkedPullback φ P = I.biUnion B := by
      ext x
      constructor
      · intro hx
        have hpx := (Finset.mem_filter.mp hx).2
        by_cases hsome : ∃ i : Fin k, x ∈ B i
        · obtain ⟨i,hi⟩ := hsome
          have hpi : i.castSucc ∈ P := hAssign hi ▸ hpx
          exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi⟩,hi⟩
        · exact False.elim (hMarkLast (hAssignLast hsome ▸ hpx))
      · intro hx
        obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
        have hp := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hAssign hxi).symm ▸ hp⟩
    have hArg :
        (⟨unmarkedPullback φ P,unmarkedPullback_nonempty hOnto hP hmark⟩ : NonemptySubsets n) =
          ⟨I.biUnion B,blockUnion_nonempty hB hI⟩ :=
      Subtype.ext hUnion
    rw [hArg]
    exact hColor I hI

end OrdinalGraphEmbeddings
