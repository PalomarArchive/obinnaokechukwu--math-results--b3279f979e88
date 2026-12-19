module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.LiminfLimsup

/-! Unique sums and local density. -/

public section

open scoped BigOperators Classical

namespace UniqueSums

/-- The natural numbers with base-four digits only zero or one, equivalently with all odd-indexed binary digits zero. -/
@[expose] def CantorFour : Set ℕ := {n | ∀ j, Odd j → n.testBit j = false}

/-- The j-th component map: multiply one plus four times the odd number 2j+1 times u by the scale 4^j. -/
@[expose] def piece (j u : ℕ) : ℕ := 4^j * (1 + 4*(2*j+1)*u)

/-- The union of the images of the base-four digit set under all the component maps. -/
@[expose] def explicitA : Set ℕ := {a | ∃ j u, u ∈ CantorFour ∧ a = piece j u}

/-- The finite set of members of A at or below the real cutoff x. -/
@[expose] noncomputable def prefFin (A : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊+1)).filter fun n => n ∈ A ∧ (n:ℝ) ≤ x

/-- The number of members of A at or below x, expressed as a real number. -/
@[expose] noncomputable def prefCount (A : Set ℕ) (x : ℝ) : ℝ := (prefFin A x).card

/-- The cumulative count is bounded above and below by positive constant multiples of the square root for every sufficiently large real cutoff. -/
@[expose] def SqrtOrder (A : Set ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
    c*Real.sqrt x ≤ prefCount A x ∧ prefCount A x ≤ C*Real.sqrt x

/-- The image of A under multiplication by two. -/
@[expose] def doubleSet (A : Set ℕ) : Set ℕ := (2*·) '' A

/-- Two choices of one element from each indexed set have the same sum only if the choices agree in every coordinate. -/
@[expose] def UniqueSumsFamily {r : ℕ} (A : Fin r → Set ℕ) : Prop :=
  Function.Injective (fun x : (i : Fin r) → A i => ∑ i, (x i).val)

/-- The number of members of A in the real interval from x inclusive to y exclusive, expressed as a real number. -/
@[expose] noncomputable def halfOpenCount (A : Set ℕ) (x y : ℝ) : ℝ :=
  ((Finset.range (⌊y⌋₊+1)).filter (fun z => z ∈ A ∧ x ≤ (z:ℝ) ∧ (z:ℝ) < y)).card

/-- In each coordinate i, the count in [x, 2x) lies between two positive multiples of x to the power α i for all sufficiently large x. -/
@[expose] def Regular {r : ℕ} (A : Fin r → Set ℕ) (α : Fin r → ℝ) : Prop :=
  ∀ i, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
  c*x^(α i) ≤ halfOpenCount (A i) x (2*x) ∧ halfOpenCount (A i) x (2*x) ≤ C*x^(α i)

/-- The members of A in cell j of length 2^(n-k), including the left endpoint but not the right. The subtraction is in the natural numbers. -/
@[expose] noncomputable def dyadicCell (A : Set ℕ) (n k j : ℕ) : Finset ℕ :=
  (Finset.Ico (j*2^(n-k)) ((j+1)*2^(n-k))).filter (· ∈ A)

/-- Nonnegative demands indexed by coordinate, height and depth. They vanish above the natural floor of exponent times height and are nonincreasing at positive depths. -/
structure DemandArray (r : ℕ) (α : Fin r → ℝ) where
  demand : Fin r → ℕ → ℕ → ℝ
  nonneg : ∀ i n k, 0 ≤ demand i n k
  beyond : ∀ i (n k : ℕ), ⌊α i*n⌋₊ < k → demand i n k = 0
  mono : ∀ i n k l, 1 ≤ k → k ≤ l → demand i n l ≤ demand i n k

/-- In each coordinate, the sums of demands at depths n-h over h < n ≤ N have a common upper bound independent of h and N. -/
@[expose] def BoundedBudget {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) : Prop :=
  ∀ i, ∃ D : ℝ, ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N, u.demand i n (n-h) ≤ D

/-- A family of positive natural numbers with regular counts and unique sums. One positive constant scales all demands so the rounded-down requirements hold in every stated dyadic cell. -/
@[expose] def Realizes {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (A : Fin r → Set ℕ) : Prop :=
  (∀ i a, a ∈ A i → 0 < a) ∧ Regular A α ∧ UniqueSumsFamily A ∧
  ∃ c > (0:ℝ), ∀ i (n k j : ℕ), 1 ≤ n → 1 ≤ k → k ≤ ⌊α i*n⌋₊ →
    2^(k-1) ≤ j → j < 2^k →
    ⌊c * (2:ℝ)^(α i*n-k) * u.demand i n k⌋₊ ≤ (dyadicCell (A i) n k j).card

/-- The explicit set is infinite and positive and forms a unique-sum pair with its double. Both have square-root cumulative counts and, for each positive c, a common square-root lower bound in every sufficiently late interval (x, (1+c)x]. -/
theorem explicit_local_density :
    explicitA.Infinite ∧ (∀ n ∈ explicitA, 0 < n) ∧
    Function.Injective (fun z : explicitA × doubleSet explicitA => z.1.val+z.2.val) ∧
    (∀ (c : ℝ), 0 < c → ∃ η > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
      η*Real.sqrt x ≤ min (prefCount explicitA ((1+c)*x)-prefCount explicitA x)
        (prefCount (doubleSet explicitA) ((1+c)*x)-prefCount (doubleSet explicitA) x)) ∧
    SqrtOrder explicitA ∧ SqrtOrder (doubleSet explicitA) := by
  sorry

/-- For two or more coordinates with positive exponents summing to one, a demand array has a realizing family exactly when its diagonal budgets are bounded. -/
theorem exact_dyadic_criterion {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (u : DemandArray r α) :
    (∃ A,Realizes u A) ↔ BoundedBudget u := by
  sorry

end UniqueSums

namespace UniqueSums.Extremal
open Filter Topology

/-- Addition is injective on the set of ordered pairs with first entry in A and second entry in B. -/
@[expose] def PairUnique (A B : Set ℕ) := Set.InjOn (fun x : ℕ×ℕ=>x.1+x.2) (A ×ˢ B)

/-- The finite set of members of A no greater than the natural cutoff n. -/
@[expose] noncomputable def initial (A : Set ℕ) (n : ℕ) := (Finset.range (n+1)).filter (·∈A)

/-- The finite Cartesian product of the two sets truncated at the same natural cutoff. -/
@[expose] noncomputable def square (A B : Set ℕ) (n : ℕ) := initial A n ×ˢ initial B n

/-- The number of ordered pairs with both entries at or below n. -/
@[expose] noncomputable abbrev P (A B : Set ℕ) (n : ℕ) := (square A B n).card

/-- The smaller of the two cumulative counts at n. -/
@[expose] noncomputable def F (A B : Set ℕ) (n : ℕ) : ℕ := min (initial A n).card (initial B n).card

/-- The number of pairs in the truncated product divided by n, using real division. -/
@[expose] noncomputable def pairRate (A B : Set ℕ) (n : ℕ) : ℝ := (P A B n:ℝ)/n

/-- The smaller cumulative count divided by the square root of n, using real division. -/
@[expose] noncomputable def minRate (A B : Set ℕ) (n : ℕ) : ℝ := (F A B n:ℝ)/Real.sqrt n

/-- The upper limit of the normalized pair counts as the natural cutoff tends to infinity. -/
@[expose] noncomputable def SP (A B : Set ℕ) := limsup (pairRate A B) atTop

/-- The lower limit of the normalized smaller counts as the natural cutoff tends to infinity. -/
@[expose] noncomputable def IN (A B : Set ℕ) := liminf (minRate A B) atTop

/-- For infinite unique-sum pairs, IN is at most five times the fourth root of 2-SP. Every larger exponent fails for some such pair, whatever real constant is proposed. This does not assert that five is optimal. -/
theorem sharp_fourth_root_law :
    (∀ A B : Set ℕ, A.Infinite → B.Infinite → PairUnique A B →
      IN A B≤5*(2-SP A B)^(1/4:ℝ)) ∧
    ∀ β : ℝ, 1/4<β → ∀ C : ℝ, ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ PairUnique A B ∧
      C*(2-SP A B)^β<IN A B := by
  sorry

/-- For a unique-sum pair, using real rather than natural cutoffs leaves both limiting rates SP and IN unchanged. -/
theorem real_cut_rates {A B : Set ℕ} (hu : PairUnique A B) :
    limsup (fun x : ℝ => prefCount A x*prefCount B x/x) atTop=SP A B ∧
    liminf (fun x : ℝ => min (prefCount A x) (prefCount B x)/Real.sqrt x) atTop=IN A B := by
  sorry

end UniqueSums.Extremal
