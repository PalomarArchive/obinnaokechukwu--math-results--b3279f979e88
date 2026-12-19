module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # Binary words, separate books, exact sum capacity and binomial parameters
The channel uses ordinary addition, not XOR. The supremum is over all positive lengths.
Paper: introduction, Table 1 and (8).
-/
noncomputable section
open Finset
namespace AdderBounds

abbrev Word (n : ℕ) (α : Type) := Fin n → α
abbrev Books (t n : ℕ) := Fin t → Finset (Word n (Fin 2))
variable {t n : ℕ}

/-- The Cartesian product, not an arbitrary selection of tuples. -/
abbrev Message (A : Books t n) := (j : Fin t) → ↥(A j)

def output (A : Books t n) (x : Message A) : Word n ℕ :=
  fun i => ∑ j, ((x j).val i).val

def ZeroError (A : Books t n) : Prop :=
  (∀ j, (A j).Nonempty) ∧ Function.Injective (output A)

def rate (A : Books t n) : ℝ :=
  (∑ j, Real.logb 2 (A j).card) / n

def attainable (t : ℕ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ A : Books t n, ZeroError A ∧ rate A = r}

def capacity (t : ℕ) : ℝ := sSup (attainable t)

/-- Binomial law of the sum of j independent fair bits. -/
def binMass (j s : ℕ) : ℝ := (j.choose s : ℝ) / 2 ^ j

def h (j : ℕ) : ℝ :=
  ∑ s ∈ range (j+1), -binMass j s * Real.logb 2 (binMass j s)

def curvature (t : ℕ) : ℝ :=
  sInf {v | ∃ j : ℕ, 1 ≤ j ∧ j < t ∧
    v = Real.logb 2 (((j:ℝ)+1) * ((↑(t-j):ℝ)+1) / (j * (↑(t-j):ℝ)))}

def cStar (t : ℕ) := Real.logb 2 (Real.cosh (curvature t * Real.log 2 / 4))
def leftSize (t : ℕ) := t / 2
def rightSize (t : ℕ) := t - leftSize t
def delta (t : ℕ) := (h t - h (rightSize t)) / 2
def u (t j : ℕ) := Real.logb 2 ((j : ℝ) / ((2:ℝ) ^ delta t - 1))
def eta (t : ℕ) := cStar t * (h (leftSize t) - delta t) /
  (u t (leftSize t) * u t (rightSize t))

/-- The explicit (8), without any free parameters. -/
def upper (t : ℕ) := h t - eta t * delta t / (1 + eta t)

def TwoSenderConverse : Prop := capacity 2 < 1.46015
def AllSenderConverse : Prop :=
  ∀ t : ℕ, 2 ≤ t → capacity t ≤ upper t ∧ upper t < h t
def TableOne : Prop :=
  1.3204356 < capacity 2 ∧ 1.5438587 < capacity 3 ∧ 1.7514200 < capacity 4 ∧
  1.9057883 < capacity 5 ∧ 2.0104726 < capacity 6 ∧ 2.0832866 < capacity 7 ∧
  2.1684421 < capacity 8

end AdderBounds
