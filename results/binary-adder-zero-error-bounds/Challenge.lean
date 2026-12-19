module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

public section

noncomputable section
open Finset
open scoped BigOperators

namespace AdderBounds

/-- A word of length n with letters in the type α. -/
@[expose] abbrev Word (n : ℕ) (α : Type) := Fin n → α

/-- One finite book of binary words of length n for each of the t senders. -/
@[expose] abbrev Books (t n : ℕ) := Fin t → Finset (Word n (Fin 2))

variable {t n : ℕ}

/-- A tuple choosing exactly one word from each sender’s book, with no restriction on joint choices. -/
@[expose] abbrev Message (A : Books t n) := (j : Fin t) → ↥(A j)

/-- The received word is the coordinatewise ordinary natural-number sum of the chosen binary words, not a sum modulo two. -/
@[expose] def output (A : Books t n) (x : Message A) : Word n ℕ :=
  fun i => ∑ j, ((x j).val i).val

/-- Every sender has a nonempty book, and the received word uniquely identifies the entire tuple. -/
@[expose] def ZeroError (A : Books t n) : Prop :=
  (∀ j, (A j).Nonempty) ∧ Function.Injective (output A)

/-- The sum of the base-two logarithms of the book sizes, divided by the block length. -/
@[expose] def rate (A : Books t n) : ℝ :=
  (∑ j, Real.logb 2 (A j).card) / n

/-- The rates of actual zero-error codes of positive block length for t senders. -/
@[expose] def attainable (t : ℕ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ A : Books t n, ZeroError A ∧ rate A = r}

/-- The supremum of the attainable zero-error sum rates for t senders. -/
@[expose] def capacity (t : ℕ) : ℝ := sSup (attainable t)

/-- The probability that the sum of j independent fair bits is s. -/
@[expose] def binMass (j s : ℕ) : ℝ := (j.choose s : ℝ) / 2 ^ j

/-- Shannon entropy in bits of the sum of j independent fair bits. -/
@[expose] def h (j : ℕ) : ℝ :=
  ∑ s ∈ range (j+1), -binMass j s * Real.logb 2 (binMass j s)

/-- The infimum of the displayed log-curvature terms over splits with both parts positive. -/
@[expose] def curvature (t : ℕ) : ℝ :=
  sInf {v | ∃ j : ℕ, 1 ≤ j ∧ j < t ∧
    v = Real.logb 2 (((j:ℝ)+1) * ((↑(t-j):ℝ)+1) / (j * (↑(t-j):ℝ)))}

/-- The explicit positive-split coefficient obtained by applying the base-two logarithm to a hyperbolic cosine of the curvature scale. -/
@[expose] def cStar (t : ℕ) := Real.logb 2 (Real.cosh (curvature t * Real.log 2 / 4))

/-- The number of senders in the first group, the floor of half the total. -/
@[expose] def leftSize (t : ℕ) := t / 2

/-- The number of senders in the other group after subtracting the first group’s size. -/
@[expose] def rightSize (t : ℕ) := t - leftSize t

/-- Half the increase in fair-sum entropy from the second group to all senders. -/
@[expose] def delta (t : ℕ) := (h t - h (rightSize t)) / 2

/-- The paper’s auxiliary base-two logarithm for a group of size j at total size t. -/
@[expose] def u (t j : ℕ) := Real.logb 2 ((j : ℝ) / ((2:ℝ) ^ delta t - 1))

/-- The explicit gain parameter built from the entropy, curvature and the two group logarithms. -/
@[expose] def eta (t : ℕ) := cStar t * (h (leftSize t) - delta t) /
  (u t (leftSize t) * u t (rightSize t))

/-- The paper’s explicit upper bound in equation (8), expressed in bits, with no adjustable choices. -/
@[expose] def upper (t : ℕ) := h t - eta t * delta t / (1 + eta t)

/-- The target strict upper bound of 1.46015 bits per use for two senders. -/
@[expose] def TwoSenderConverse : Prop := capacity 2 < 1.46015

/-- For each t at least two, the explicit bound lies at or above the zero-error capacity and strictly below the fair-sum entropy. -/
@[expose] def AllSenderConverse : Prop :=
  ∀ t : ℕ, 2 ≤ t → capacity t ≤ upper t ∧ upper t < h t

/-- The seven strict achievable-capacity lower bounds in the last column of Table 1, for sender counts two through eight. -/
@[expose] def TableOne : Prop :=
  1.3204356 < capacity 2 ∧ 1.5438587 < capacity 3 ∧ 1.7514200 < capacity 4 ∧
  1.9057883 < capacity 5 ∧ 2.0104726 < capacity 6 ∧ 2.0832866 < capacity 7 ∧
  2.1684421 < capacity 8

/-- Theorem 1: two-sender zero-error sum capacity is strictly below 1.46015 bits per channel use. -/
theorem two_sender_converse : TwoSenderConverse := by
  sorry

/-- Theorem 2: for every sender count at least two, the exact explicit upper bound holds and lies strictly below fair-sum entropy. -/
theorem all_sender_converse : AllSenderConverse := by
  sorry

/-- Theorem 3: the seven stated strict lower bounds hold for actual independent binary books with distinct integer sums. -/
theorem table_one : TableOne := by
  sorry

/-- Appendix A: the residual-code argument gives the displayed stronger uniform upper bound on unrestricted two-sender zero-error capacity. -/
theorem appendix_upper : capacity 2 ≤ 1.4601495-0.013*0.00164/1.16 := by
  sorry

/-- Appendix A: the stronger bound implies strict two-sender zero-error capacity below 1.460132 bits per channel use. -/
theorem residual_converse : capacity 2 < 1.460132 := by
  sorry

end AdderBounds
