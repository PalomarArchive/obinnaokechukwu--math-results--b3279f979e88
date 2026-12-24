module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite coordinate experiment in §4

All probabilities are exact real finite sums. Columns are sampled independently, and
entries within each column independently. The two binary phases differ in their law. -/

namespace Patience.Primitive

/-- A normalized probability distribution on a finite sample space. -/
public structure FiniteLaw (a : Type) [Fintype a] where
  weight : a → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteLaw

/-- Probability of a finite event. -/
@[expose] public noncomputable def prob {a : Type} [Fintype a] (μ : FiniteLaw a) (E : a → Prop) : ℝ :=
  open Classical in ∑ x, if E x then μ.weight x else 0

/-- Independent, not necessarily identically distributed coordinates. -/
@[expose] public noncomputable def independent {i : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ j, Fintype (a j)] (μ : ∀ j, FiniteLaw (a j)) : FiniteLaw (∀ j, a j) := by
  classical
  exact ⟨fun x => ∏ j, (μ j).weight (x j), fun x => Finset.prod_nonneg (fun j _ => (μ j).nonneg (x j)),
    by rw [← Fintype.prod_sum]; simp [fun j => (μ j).total]⟩

/-- True means a perturbation occurs. -/
@[expose] public noncomputable def coin (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : FiniteLaw Bool where
  weight := fun x => if x then u else 1-u
  nonneg := fun x => by cases x <;> simp <;> linarith
  total := by simp

public theorem coin_weight (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (x : Bool) :
    (coin u hu hu').weight x = if x then u else 1-u := rfl

/-- Uniform law on the integers 0 through H−1 (represented by Fin H). -/
@[expose] public noncomputable def uniformFin (H : ℕ) (hH : 0 < H) : FiniteLaw (Fin H) where
  weight := fun _ => (H : ℝ)⁻¹
  nonneg := by intros; positivity
  total := by simp [Nat.ne_of_gt hH]

public theorem independent_weight {i : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ j, Fintype (a j)] (μ : ∀ j, FiniteLaw (a j)) (x : ∀ j, a j) :
    (independent μ).weight x = ∏ j, (μ j).weight (x j) := rfl

end FiniteLaw

/-- Column phases: sparse perturbation, fair bits, or large alphabet. -/
public abbrev Phase (s t f : ℕ) := Fin s ⊕ (Fin t ⊕ Fin f)

@[expose] public def EntryChoice {s t f : ℕ} (H : ℕ) : Phase s t f → Type
  | .inl _ => Bool
  | .inr (.inl _) => Bool
  | .inr (.inr _) => Fin H

public instance entryChoiceFintype {s t f : ℕ} (H : ℕ) :
    (j : Phase s t f) → Fintype (EntryChoice H j)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr (.inl _) => inferInstanceAs (Fintype Bool)
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin H))

/-- Independent sampling from the actual three alphabets in the primitive construction. -/
@[expose] public noncomputable def entryLaw {s t f : ℕ} (H : ℕ) (hH : 0 < H)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (j : Phase s t f) → FiniteLaw (EntryChoice H j)
  | .inl _ => FiniteLaw.coin u hu hu'
  | .inr (.inl _) => FiniteLaw.coin (1/2) (by norm_num) (by norm_num)
  | .inr (.inr _) => FiniteLaw.uniformFin H hH

public abbrev Draw (h s t f : ℕ) := (j : Phase s t f) → Fin h → EntryChoice (h^20) j

@[expose] public noncomputable def experiment {h s t f : ℕ} (hh : 0 < h)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : FiniteLaw (Draw h s t f) :=
  FiniteLaw.independent (i := Phase s t f) (a := fun j => Fin h → EntryChoice (h^20) j)
  (fun j => FiniteLaw.independent (i := Fin h) (a := fun _ => EntryChoice (h^20) j) (fun _ : Fin h =>
    entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j))

/-- The first sign block is q(J−H')/2, with a unit move toward the opposite endpoint
on precisely those coordinates whose sampled bit is true. Use signPlus=true for H'=+1. -/
@[expose] public def sampledMatrix {h s t f : ℕ} (q : ℕ) (signPlus : Fin h → Fin s → Bool)
    (x : Draw h s t f) : Matrix (Fin h) (Phase s t f) ℤ := Matrix.of fun i j =>
  match j with
  | .inl k => if signPlus i k then (if (show Bool from x (.inl k) i) then 1 else 0)
              else (if (show Bool from x (.inl k) i) then (q : ℤ)-1 else q)
  | .inr (.inl k) => if (show Bool from x (.inr (.inl k)) i) then 1 else 0
  | .inr (.inr k) => ((x (.inr (.inr k)) i).val : ℤ)

public theorem experiment_atom {h s t f : ℕ} (hh : 0 < h) (u : ℝ) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (x : Draw h s t f) :
    (experiment hh u hu hu').weight x =
      ∏ j, ∏ i, (entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j).weight (x j i) := rfl

public theorem sampled_grid {h s t f q : ℕ} (hq : 1 ≤ q)
    (signPlus : Fin h → Fin s → Bool) (x : Draw h s t f) (i : Fin h) :
    (∀ k, 0 ≤ sampledMatrix q signPlus x i (.inl k) ∧ sampledMatrix q signPlus x i (.inl k) ≤ q) ∧
    (∀ k, 0 ≤ sampledMatrix q signPlus x i (.inr (.inl k)) ∧
      sampledMatrix q signPlus x i (.inr (.inl k)) ≤ q) ∧
    (∀ k, 0 ≤ sampledMatrix q signPlus x i (.inr (.inr k)) ∧
      sampledMatrix q signPlus x i (.inr (.inr k)) < (h : ℤ)^20) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp [sampledMatrix]; split <;> split <;> omega
  · simp [sampledMatrix]; split <;> omega
  · simp [sampledMatrix]; exact_mod_cast (x (.inr (.inr k)) i).isLt

end Patience.Primitive
