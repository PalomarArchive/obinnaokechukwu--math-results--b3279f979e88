module
public import Patience.PrimitiveProbability

/-! # Per-row and per-column change counts in the actual sampled matrix -/

namespace Patience.Primitive

open FiniteLaw

private theorem coin_true (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (coin u hu hu').prob (fun z => z = true) = u := by simp [prob,coin]

private def rowBit {h s t f H : ℕ} (i : Fin h) :
    (j : Phase s t f) → (Fin h → EntryChoice H j) → Prop
  | .inl _, v => (show Bool from v i) = true
  | .inr _, _ => True

private def colBits {h s t f H : ℕ} (I : Finset (Fin h)) :
    (j : Phase s t f) → (Fin h → EntryChoice H j) → Prop
  | .inl _, v => ∀ i ∈ I, (show Bool from v i) = true
  | .inr _, _ => True

private theorem single_bit {h : ℕ} (i : Fin h) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (independent (fun _ : Fin h => coin u hu hu')).prob (fun v => v i = true) = u := by
  simpa [coin_true] using independent_cylinder (fun _ : Fin h => coin u hu hu') {i}
    (fun _ z => z = true)

public theorem sparse_row_cylinder {h s t f : ℕ} (hh : 0 < h) (i : Fin h)
    (J : Finset (Fin s)) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (experiment (s := s) (t := t) (f := f) hh u hu hu').prob
      (fun x => ∀ j ∈ J, (show Bool from x (.inl j) i) = true) = u^J.card := by
  let μ (j : Phase s t f) := independent (fun _ : Fin h =>
    entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)
  let em : Fin s ↪ Phase s t f := Function.Embedding.inl
  let E := @rowBit h s t f (h^20) i
  change (independent μ).prob _ = _
  have h := independent_cylinder μ (J.map em) E
  have hprob (j : Fin s) : (μ (em j)).prob (E (em j)) = u := single_bit i u hu hu'
  simpa [em, E, rowBit, Finset.prod_map, hprob] using h

public theorem sparse_column_cylinder {h s t f : ℕ} (hh : 0 < h) (j : Fin s)
    (I : Finset (Fin h)) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (experiment (s := s) (t := t) (f := f) hh u hu hu').prob
      (fun x => ∀ i ∈ I, (show Bool from x (.inl j) i) = true) = u^I.card := by
  let μ (k : Phase s t f) := independent (fun _ : Fin h =>
    entryLaw (h^20) (Nat.pow_pos hh) u hu hu' k)
  let E := @colBits h s t f (h^20) I
  change (independent μ).prob _ = _
  have hk := independent_cylinder μ {Sum.inl j} E
  have hp : (μ (.inl j)).prob (E (.inl j)) = u^I.card := by
    change (independent (fun _ : Fin h => coin u hu hu')).prob (fun v => ∀ i ∈ I, v i = true) = _
    simpa [coin_true] using independent_cylinder (fun _ : Fin h => coin u hu hu') I
      (fun _ z => z = true)
  simpa [hp, E,colBits] using hk

/-- Probability in the full experiment (not a separate one-column experiment) that
some sparse row or column sees ≥r moves. This is the finite union bound used in §4. -/
public theorem change_count_tail {h s t f : ℕ} (hh : 0 < h) (r : ℕ)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (experiment (s := s) (t := t) (f := f) hh u hu hu').prob (fun x =>
      (∃ i : Fin h, r ≤ (Finset.univ.filter fun j : Fin s => (show Bool from x (.inl j) i) = true).card) ∨
      (∃ j : Fin s, r ≤ (Finset.univ.filter fun i : Fin h => (show Bool from x (.inl j) i) = true).card)) ≤
      h*((s.choose r : ℝ)*u^r) + s*((h.choose r : ℝ)*u^r) := by
  let μ := experiment (s := s) (t := t) (f := f) hh u hu hu'
  let R (i : Fin h) (x : Draw h s t f) :=
    r ≤ (Finset.univ.filter fun j : Fin s => (show Bool from x (.inl j) i) = true).card
  let C (j : Fin s) (x : Draw h s t f) :=
    r ≤ (Finset.univ.filter fun i : Fin h => (show Bool from x (.inl j) i) = true).card
  have hR (i : Fin h) : μ.prob (R i) ≤ (s.choose r : ℝ)*u^r := by
    simpa using count_tail μ (fun x j => (show Bool from x (.inl j) i)) u r
      (fun J => sparse_row_cylinder hh i J u hu hu')
  have hC (j : Fin s) : μ.prob (C j) ≤ (h.choose r : ℝ)*u^r := by
    simpa using count_tail μ (fun x i => (show Bool from x (.inl j) i)) u r
      (fun I => sparse_column_cylinder hh j I u hu hu')
  refine le_trans (μ.union_bound (Finset.univ : Finset (Fin h ⊕ Fin s)) (Sum.elim R C) _ ?_) ?_
  · rintro x (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨Sum.inl i, Finset.mem_univ _, hi⟩
    · exact ⟨Sum.inr j, Finset.mem_univ _, hj⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hR i)
      (by simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hC j)

end Patience.Primitive
