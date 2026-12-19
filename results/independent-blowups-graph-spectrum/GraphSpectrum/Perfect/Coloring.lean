module

public import GraphSpectrum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! # Coloring adjacent replicas (§6)

The colors of the copies of a vertex must be different. Store the coloring
as a family of independent sets of original vertices, one set for each
color, counting each vertex as many times as it has adjacent copies.
This avoids transporting induced subgraphs along a renaming of twins.
-/

noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum

/-- Every induced subgraph can be colored with its own clique number. -/
def Graph.Perfect (G : Graph) : Prop :=
  ∀ S : Set G.V, (G.graph.induce S).Colorable (G.graph.induce S).cliqueNum

namespace Replication
variable {G : Graph} {a : G.V → ℕ} {q : ℕ}

/-- All cliques of the replicated graph fit in the palette. -/
def Budget (G : Graph) (a : G.V → ℕ) (q : ℕ) : Prop :=
  ∀ C : Finset G.V, G.graph.IsClique C → ∑ x ∈ C, a x ≤ q

/-- A proper coloring with one occurrence per replica, allowing empty classes. -/
def Coloring (G : Graph) (a : G.V → ℕ) (q : ℕ) : Prop :=
  ∃ c : Fin q → Finset G.V, (∀ i, G.graph.IsIndepSet (c i)) ∧
    ∀ x, (∑ i, if x ∈ c i then 1 else 0) = a x

/-- With no twins the support is simply an induced graph. -/
private theorem simple (hp : G.Perfect) (h : Budget G a q) (ha : ∀ x, a x ≤ 1) :
    Coloring G a q := by
  let S : Set G.V := {x | a x = 1}
  have hbound : (G.graph.induce S).cliqueNum ≤ q := by
    obtain ⟨C, hc⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G.graph.induce S)
    have hC : G.graph.IsClique (C.image Subtype.val) := by
      intro x hx y hy hne
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact SimpleGraph.induce_adj.mp
        (hc.isClique hu hv fun e => hne (congrArg Subtype.val e))
    apply le_trans _ (h _ hC)
    rw [sum_image Subtype.val_injective.injOn]
    have hone : ∀ u : S, a u = 1 := fun u => u.property
    simp [hone, hc.card_eq]
  obtain ⟨f⟩ := (hp S).mono hbound
  refine ⟨fun i => univ.filter fun x => ∃ hx : x ∈ S, f ⟨x, hx⟩ = i, ?_, ?_⟩
  · intro i x hx y hy _ hxy
    obtain ⟨hsx, hfx⟩ := (mem_filter.mp hx).2
    obtain ⟨hsy, hfy⟩ := (mem_filter.mp hy).2
    exact f.valid (SimpleGraph.induce_adj.mpr hxy) (hfx.trans hfy.symm)
  · intro x
    by_cases hx : x ∈ S
    · have h1 : a x = 1 := hx
      simp [hx, h1]
    · have hn : a x ≠ 1 := hx
      have hz : a x = 0 := by have := ha x; omega
      simp [hx, hz]

/-- No single class contributes twice to a clique. -/
private theorem one_color {C T : Finset G.V} (hc : G.graph.IsClique C)
    (hi : G.graph.IsIndepSet T) : (∑ x ∈ C, if x ∈ T then 1 else 0 : ℕ) ≤ 1 := by
  rw [sum_boole, Nat.cast_id]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxc,hxt⟩ := mem_filter.mp hx
  obtain ⟨hyc,hyt⟩ := mem_filter.mp hy
  exact by_contra fun hne => hi hxt hyt hne (hc hxc hyc hne)

/-- When the total counting the copies on a clique is q, all q colors occur. -/
private theorem full_uses_every_color {C : Finset G.V} (hC : G.graph.IsClique C)
    {c : Fin q → Finset G.V} (hc : ∀ i, G.graph.IsIndepSet (c i))
    (he : ∀ x, (∑ i, if x ∈ c i then 1 else 0) = a x)
    (ht : ∑ x ∈ C, a x = q) (i : Fin q) : ∃ y ∈ C, y ∈ c i := by
  by_contra! hn
  have hzero : (∑ x ∈ C, if x ∈ c i then 1 else 0 : ℕ) = 0 :=
    sum_eq_zero fun x hx => ite_eq_right (hn x hx)
  have hlt : (∑ j, ∑ x ∈ C, if x ∈ c j then 1 else 0 : ℕ) < ∑ _j : Fin q, 1 :=
    sum_lt_sum (fun j _ => one_color hC (hc j))
      ⟨i, mem_univ i, hzero.trans_lt Nat.zero_lt_one⟩
  rw [sum_comm] at hlt
  simp only [he, ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
  exact lt_irrefl q hlt

private def discard (a : G.V → ℕ) (T : Finset G.V) (x : G.V) : ℕ :=
  a x - if x ∈ T then 1 else 0

private theorem discard_le (a : G.V → ℕ) (T : Finset G.V) (x : G.V) :
    discard a T x ≤ a x := Nat.sub_le _ _

private theorem discard_lt {C T : Finset G.V} {x : G.V} (hc : x ∈ C) (ht : x ∈ T)
    (hx : 0 < a x) : ∑ y ∈ C, discard a T y < ∑ y ∈ C, a y := by
  apply sum_lt_sum (fun y _ => discard_le _ _ y)
  exact ⟨x, hc, by simp only [discard, ite_eq_left ht]; omega⟩

/-- Lovász replication, simultaneously for arbitrary finite multiplicities.
Color with one fewer copy of x. A class containing x meets every full
clique, including those missing x, so taking that class away from the
original demands leaves a problem with one fewer color. -/
theorem replication (hp : G.Perfect) (h : Budget G a q) : Coloring G a q := by
  induction hn : ∑ x, a x using Nat.strong_induction_on generalizing a q with
  | h n ih =>
    by_cases hsmall : ∀ x, a x ≤ 1
    · exact simple hp h hsmall
    push Not at hsmall
    obtain ⟨x, hx⟩ := hsmall
    let b := discard a {x}
    have hb : Budget G b q :=
      fun C hC => (sum_le_sum fun y _ => discard_le _ _ y).trans (h C hC)
    have hbn : ∑ y, b y < n :=
      (discard_lt (mem_univ x) (mem_singleton_self x) (by omega : 0 < a x)).trans_eq hn
    obtain ⟨c, hc, he⟩ := ih _ hbn hb rfl
    obtain ⟨i, hi⟩ : ∃ i : Fin q, x ∈ c i := by
      by_contra! hmiss
      have hz := he x
      simp [hmiss, b, discard] at hz
      omega
    cases q with
    | zero => exact Fin.elim0 i
    | succ k =>
      have hpos (y : G.V) (hy : y ∈ c i) : 0 < a y := by
        have hb1 : (if y ∈ c i then 1 else 0) ≤ b y := by
          rw [← he]
          exact single_le_sum (f := fun j => if y ∈ c j then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [ite_eq_left hy] at hb1
        exact hb1.trans (discard_le _ _ _)
      let d := discard a (c i)
      have hd : Budget G d k := by
        intro C hC
        apply Nat.le_of_lt_succ
        rcases (h C hC).lt_or_eq with hlt | ht
        · exact lt_of_le_of_lt (sum_le_sum fun y _ => discard_le _ _ y) hlt
        obtain ⟨y, hy, hi'⟩ : ∃ y ∈ C, y ∈ c i := by
          by_cases hxc : x ∈ C
          · exact ⟨x, hxc, hi⟩
          apply full_uses_every_color hC hc he _ i
          apply Eq.trans _ ht
          refine sum_congr rfl fun y hy => ?_
          have hne : y ≠ x := fun e => hxc (e ▸ hy)
          simp [b, discard, hne]
        exact (discard_lt hy hi' (hpos y hi')).trans_eq ht
      have hdn : ∑ y, d y < n := (discard_lt (mem_univ x) hi (hpos x hi)).trans_eq hn
      obtain ⟨e, hf, hg⟩ := ih _ hdn hd rfl
      refine ⟨Fin.cons (α := fun _ => Finset G.V) (c i) e, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using hc i
        | succ j => simpa using hf j
      · intro y
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hg, d, discard]
        by_cases hy : y ∈ c i
        · have := hpos y hy
          simp only [ite_eq_left hy]
          omega
        · simp [hy]

theorem size_bound (hc : Coloring G a q) : ∑ x, a x ≤ q * G.alpha := by
  obtain ⟨c, hi, he⟩ := hc
  simp_rw [← he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin q, G.alpha := by
      apply sum_le_sum
      intro i _
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      exact (hi i).card_le_indepNum
    _ = _ := by simp

end Replication
end GraphSpectrum
