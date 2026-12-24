module
public import OrdinalGraphEmbeddings.OutputColor
import all OrdinalGraphEmbeddings.OutputColor
import OrdinalGraphEmbeddings.SortedArcs
import all OrdinalGraphEmbeddings.SortedArcs
import all OrdinalGraphEmbeddings.AlternatingWalk
import all OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.Interface
import OrdinalGraphEmbeddings.InfiniteRamsey

public section
open scoped Ordinal
universe u v

namespace OrdinalGraphEmbeddings

private def typedArcOfSorted {r : ℕ} (u : Fin (2*r) ↪o ℕ) (i : Fin r) : DirectedArc r :=
  ⟨sortedDropSource u i, sortedDropTarget u i, i, sortedDrop_isDrop u i⟩

private theorem typedArcOfSorted_roundtrip {r : ℕ} (a : DirectedArc r) :
    typedArcOfSorted (sortedPairedEntries (directedDrop_separated a.isDrop)) a.drop = a := by
  rcases a with ⟨x, y, i, h⟩
  obtain ⟨hx, hy⟩ := sortedDrop_roundtrip i h
  unfold typedArcOfSorted
  congr 1

private theorem typedArc_entries_mem {r : ℕ} (a : DirectedArc r) {M : Set ℕ}
    (ha : ∀ k, a.source k ∈ M ∧ a.target k ∈ M) :
    ∀ j, sortedPairedEntries (directedDrop_separated a.isDrop) j ∈ M := by
  intro j
  let k := pairedCoordinate j
  have hk := ha k
  change (if j.val%2 = 0 then min (a.source k) (a.target k)
    else max (a.source k) (a.target k)) ∈ M
  by_cases h : a.source k ≤ a.target k
  · rw [min_eq_left h, max_eq_right h]
    split
    · exact hk.1
    · exact hk.2
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    split
    · exact hk.2
    · exact hk.1

private def tableColor {r s : ℕ} (color : DirectedArc r → Fin s)
    (B : {B : Finset ℕ // B.card = 2*r}) : Fin r → Fin s :=
  fun i ↦ color (typedArcOfSorted (B.val.orderEmbOfFin B.property) i)

private theorem tableColor_on_arc {r s : ℕ} (color : DirectedArc r → Fin s)
    {M : Set ℕ} (shade : Fin r → Fin s)
    (hc : ∀ (B : Finset ℕ) (hB : B.card = 2*r), (↑B : Set ℕ) ⊆ M →
      tableColor color ⟨B, hB⟩ = shade)
    (a : DirectedArc r) (ha : ∀ k, a.source k ∈ M ∧ a.target k ∈ M) :
    color a = shade a.drop := by
  let u := sortedPairedEntries (directedDrop_separated a.isDrop)
  let B := entryFinset u
  have hB : (↑B.1 : Set ℕ) ⊆ M :=
    (entryFinset_subset_iff u M).mpr (typedArc_entries_mem a ha)
  have hEval := congrFun (hc B.1 B.2 hB) a.drop
  change color (typedArcOfSorted (B.val.orderEmbOfFin B.property) a.drop) = _ at hEval
  rw [show B.val.orderEmbOfFin B.property = u from entryFinset_sorted u,
    typedArcOfSorted_roundtrip a] at hEval
  exact hEval

private def alternatingArcEven {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j)
    (n : ℕ) : DirectedArc r :=
  ⟨alternatingTuple m i j (2*n), alternatingTuple m i j (2*n+1), i,
    (alternatingTuple_steps m i j hne n).1⟩

private def alternatingArcOdd {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j)
    (n : ℕ) : DirectedArc r :=
  ⟨alternatingTuple m i j (2*n+1), alternatingTuple m i j (2*n+2), j,
    (alternatingTuple_steps m i j hne n).2⟩

private def alternatingArcs {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j)
    (n : ℕ) : DirectedArc r :=
  if n%2 = 0 then alternatingArcEven m i j hne (n/2) else alternatingArcOdd m i j hne (n/2)

private theorem alternatingArcs_even {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j)
    (n : ℕ) : alternatingArcs m i j hne (2*n) = alternatingArcEven m i j hne n := by
  have hd : (2*n)/2 = n := by omega
  simp [alternatingArcs, hd]

private theorem alternatingArcs_odd {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j)
    (n : ℕ) : alternatingArcs m i j hne (2*n+1) = alternatingArcOdd m i j hne n := by
  have hd : (2*n+1)/2 = n := by omega
  simp [alternatingArcs, hd]

private theorem time_cases (n : ℕ) : (∃ k : ℕ, n = 2*k) ∨ (∃ k : ℕ, n = 2*k+1) := by
  by_cases h : n%2 = 0
  · exact Or.inl ⟨n/2, by omega⟩
  · exact Or.inr ⟨n/2, by omega⟩

private theorem alternatingArcs_meet {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j) :
    ∀ n, (alternatingArcs m i j hne n).target = (alternatingArcs m i j hne (n+1)).source := by
  intro n
  rcases time_cases n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [alternatingArcs_even, alternatingArcs_odd]
    rfl
  · rw [alternatingArcs_odd, show 2*k+1+1 = 2*(k+1) by omega, alternatingArcs_even]
    rfl

private theorem alternatingArcs_in_range {r : ℕ} {m : ℕ ↪o ℕ} {M : Set ℕ}
    (hm : ∀ n, m n ∈ M) (i j : Fin r) (hne : i ≠ j) (n : ℕ) :
    ∀ k, (alternatingArcs m i j hne n).source k ∈ M ∧
      (alternatingArcs m i j hne n).target k ∈ M := by
  intro k
  rcases time_cases n with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [alternatingArcs_even]
    exact ⟨hm _, hm _⟩
  · rw [alternatingArcs_odd]
    exact ⟨hm _, hm _⟩

/-- No arc colouring with fewer than r colours avoids infinite monochromatic walks. -/
theorem arcColor_count_lower {r s : ℕ} (hr : 2 ≤ r)
    (color : DirectedArc r → Fin s) (h : NoInfiniteMonochromaticWalk color) :
    r ≤ s := by
  classical
  have _positiveArity : 0 < 2*r := Nat.mul_pos (by decide)
    (lt_of_lt_of_le (by decide : 0 < 2) hr)
  obtain ⟨M, _, hM, shade, hshade⟩ :=
    infiniteRamsey (2*r) Set.univ Set.infinite_univ (tableColor color)
  let _ : Infinite M := Set.infinite_coe_iff.mpr hM
  let m := Nat.orderEmbeddingOfSet M
  have hm (n : ℕ) : m n ∈ M :=
    (Nat.orderEmbeddingOfSet_range M) ▸ ⟨n, rfl⟩
  have hinj : Function.Injective shade := by
    intro i j heq
    by_contra hne
    let arcs := alternatingArcs m i j hne
    apply h arcs (alternatingArcs_meet m i j hne)
    refine ⟨shade i, ?_⟩
    intro n
    rw [tableColor_on_arc color shade hshade (arcs n) (alternatingArcs_in_range hm i j hne n)]
    rcases time_cases n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [arcs, alternatingArcs_even, alternatingArcEven]
    · simp [arcs, alternatingArcs_odd, alternatingArcOdd, ← heq]
  simpa using Fintype.card_le_of_injective shade hinj

/-- Proposition 2, literal finite colours and genuine infinite directed walks. -/
theorem arcColor_noInfiniteWalk_iff {r s : ℕ} (hr : 2 ≤ r) :
    (∃ color : DirectedArc r → Fin s, NoInfiniteMonochromaticWalk color) ↔ r ≤ s := by
  constructor
  · rintro ⟨color, h⟩
    exact arcColor_count_lower hr color h
  · intro hrs
    refine ⟨fun a ↦ Fin.castLE hrs a.drop, ?_⟩
    intro arcs meet ⟨i, hi⟩
    apply typeColor_noInfiniteMonochromaticWalk r arcs meet
    refine ⟨(arcs 0).drop, ?_⟩
    intro n
    exact Fin.castLE_injective hrs ((hi n).trans (hi 0).symm)

/-- The ordinal obstruction applies to every weak graph homomorphism, without injectivity. -/
theorem ordinalProductHom_dimension_le {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) : r ≤ s := by
  exact arcColor_count_lower hr _ (leastOutputDrop_noInfiniteMonochromaticWalk hr hα f)

/-- Theorem 1: from an infinite source, precisely the non-smaller dimensions admit some host. -/
theorem ordinalProductHom_exists_iff (r s : ℕ) (hr : 2 ≤ r) (_hs : 1 ≤ s)
    (α : Ordinal.{u}) (hα : Ordinal.omega0 ≤ α) :
    (∃ β : Ordinal.{u}, Nonempty (ordinalProductGraph r α →g ordinalProductGraph s β)) ↔
      r ≤ s := by
  constructor
  · rintro ⟨β, ⟨f⟩⟩
    exact ordinalProductHom_dimension_le hr hα f
  · intro hrs
    exact ⟨α, ⟨ordinalPaddingHom hrs (Ordinal.omega0_pos.trans_le hα)⟩⟩

/-- The countable three-coordinate witness has no homomorphism into any two-coordinate product. -/
theorem ordinalOmegaThree_noTwoHom (β : Ordinal.{v}) :
    ¬ Nonempty (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{u}) →g
      ordinalProductGraph 2 β) := by
  rintro ⟨f⟩
  have h : 3 ≤ 2 := ordinalProductHom_dimension_le (by decide) le_rfl f
  omega

end OrdinalGraphEmbeddings
