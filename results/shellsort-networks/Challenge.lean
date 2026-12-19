module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

public section

open scoped BigOperators
open Real Finset

namespace Shellsort
variable {n : ℕ}

/-- An array is ordered at gap h if every pair of positions exactly h apart has its keys in nondecreasing order. -/
@[expose] def GapOrdered {α : Type*} [LE α] (h : ℕ) (A : Fin n → α) : Prop :=
  ∀ i j, j.val = i.val + h → A i ≤ A j

/-- The ordered position pairs within a common gap chain whose later key is strictly smaller than the earlier key. -/
@[expose] noncomputable def invPairs {α : Type*} [LT α] (h : ℕ) (A : Fin n → α) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun ij => ij.1.val < ij.2.val ∧ h ∣ (ij.2.val - ij.1.val) ∧
    A ij.2 < A ij.1

/-- The number of strict within-chain inversions at gap h. -/
@[expose] noncomputable def invCount {α : Type*} [LT α] (h : ℕ) (A : Fin n → α) : ℕ :=
  (invPairs h A).card

/-- All permutations of the n keys that are ordered at every gap in the given earlier list. -/
@[expose] noncomputable def admissible (n : ℕ) (prior : List ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun A => ∀ h ∈ prior, GapOrdered h A

/-- The maximum number of inversions at the next gap among permutations ordered at all earlier gaps. -/
@[expose] noncomputable def worst (n : ℕ) (prior : List ℕ) (h : ℕ) : ℕ :=
  (admissible n prior).sup fun A => invCount h A

/-- The separate worst inversion count at pass j, using its actual gap and the whole earlier gap prefix. -/
@[expose] noncomputable def charge (n : ℕ) (H : List ℕ) (j : Fin H.length) : ℕ :=
  worst n (H.take j.val) (H.get j)

/-- For any positive gap list with an occurring gap at most n/2, the squared log ratio minus the squared log of two is bounded by the sum of the pass log increments, which is bounded by 256/n times the summed inversion charges. -/
theorem inversion_bound {n g : ℕ} (H : List ℕ) (hp : ∀ h ∈ H, 0 < h)
    (hg : g ∈ H) (hng : 2*g ≤ n) :
    (log ((n:ℝ)/g))^2-(log 2)^2 ≤
      ∑ j : Fin H.length, ((log (2+256*(charge n H j:ℝ)/n))^2-(log 2)^2) ∧
    (∑ j : Fin H.length, ((log (2+256*(charge n H j:ℝ)/n))^2-(log 2)^2)) ≤
      256/(n:ℝ)*∑ j : Fin H.length, (charge n H j:ℝ) := by
  sorry

/-- A fixed comparator with two positions in the array, the second exactly h later than the first. -/
structure Gate (n h : ℕ) where
  lo : Fin n
  hi : Fin n
  step : hi.val = lo.val + h

namespace Gate
variable {n h : ℕ} {α : Type*} [LinearOrder α]

/-- The array obtained by swapping the two comparator positions. -/
@[expose] def exchanged (e : Gate n h) (A : Fin n → α) : Fin n → α :=
  A ∘ Equiv.swap e.lo e.hi

/-- Compare the two keys and swap only when the later key is strictly smaller. -/
@[expose] def run (e : Gate n h) (A : Fin n → α) : Fin n → α :=
  if A e.hi < A e.lo then e.exchanged A else A

end Gate

/-- A list of same-gap comparators whose endpoint list has no duplicates. -/
structure Layer (n h : ℕ) where
  gates : List (Gate n h)
  disjoint : (gates.flatMap fun e => [e.lo,e.hi]).Nodup

/-- A fixed succession of layers, all with the same positive gap less than n. -/
structure Pass (n : ℕ) where
  gap : ℕ
  pos : 0 < gap
  lt_size : gap < n
  layers : List (Layer n gap)

namespace Pass
variable {n h : ℕ} {α : Type*} [LinearOrder α]

/-- The pass comparator list in layer order. -/
@[expose] def gates (P : Pass n) := P.layers.flatMap Layer.gates

/-- The number of comparators in the pass. -/
@[expose] def size (P : Pass n) := P.gates.length

/-- The number of layers in the pass. -/
@[expose] def depth (P : Pass n) := P.layers.length

/-- Sequentially apply the fixed comparator list to the input array. -/
@[expose] def evalGates : List (Gate n h) → (Fin n → α) → (Fin n → α)
  | [], A => A
  | e::es, A => evalGates es (e.run A)

/-- Apply the comparators of this pass to the input array. -/
@[expose] def eval (P : Pass n) (A : Fin n → α) := evalGates P.gates A

end Pass

namespace Network
variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The gaps of the network passes in their actual order, including repetitions. -/
@[expose] abbrev gaps (P : List (Pass n)) := P.map Pass.gap

/-- The pass at a given index of the gap list. -/
@[expose] def passAt (P : List (Pass n)) (j : Fin (gaps P).length) : Pass n :=
  P.get ⟨j.val,by simpa using j.isLt⟩

/-- Apply the fixed passes from first to last. -/
@[expose] def run : List (Pass n) → (Fin n → α) → (Fin n → α)
  | [], A => A
  | p::ps,A => run ps (p.eval A)

/-- For a fixed key type, each pass leaves its own gap ordered on every array reached from an input through the preceding passes. -/
@[expose] def CompleteOn (P : List (Pass n)) (α : Type*) [LinearOrder α] : Prop :=
  ∀ (A : Fin n → α) (j : Fin (gaps P).length),
    GapOrdered (passAt P j).gap ((passAt P j).eval (run (P.take j.val) A))

/-- Every input of the stated key type ends in order at gap b. -/
@[expose] def Orders (P : List (Pass n)) (b : ℕ) (α : Type*) [LinearOrder α] : Prop :=
  ∀ A : Fin n → α, GapOrdered b (run P A)

/-- Reachable-input pass completeness restricted to initial permutations of n distinct keys. -/
@[expose] def CompletePerm (P : List (Pass n)) : Prop :=
  ∀ (A : Equiv.Perm (Fin n)) (j : Fin (gaps P).length),
    GapOrdered (passAt P j).gap ((passAt P j).eval (run (P.take j.val) A))

/-- Every permutation of n distinct keys ends in order at gap b. -/
@[expose] def OrdersPerm (P : List (Pass n)) (b : ℕ) : Prop :=
  ∀ A : Equiv.Perm (Fin n), GapOrdered b (run P A)

/-- Total number of comparators over the passes. -/
@[expose] def size (P : List (Pass n)) : ℕ := ∑ j, (passAt P j).size

/-- Total number of layers over the passes. -/
@[expose] def depth (P : List (Pass n)) : ℕ := ∑ j, (passAt P j).depth

universe u

/-- For 1 ≤ b ≤ n/2, every complete-pass network ordering permutations at gap b satisfies the explicit size and depth lower bounds. One fixed network meets both matching upper bounds and works for every linearly ordered key type. -/
theorem optimality {n b : ℕ} (hb : 0<b) (hbn : 2*b≤n) :
    (∀ P : List (Pass n), CompletePerm P → OrdersPerm P b →
      (n:ℝ)*(log ((n:ℝ)/b))^2 ≤ 264*size P ∧ (log ((n:ℝ)/b))^2 ≤ 132*depth P) ∧
    ∃ P : List (Pass n), (∀ (α : Type u) [LinearOrder α], CompleteOn P α ∧ Orders P b α) ∧
      (size P:ℝ) ≤ n*(4/(log 2)^2)*(log ((n:ℝ)/b))^2 ∧
      (depth P:ℝ) ≤ (8/(log 2)^2)*(log ((n:ℝ)/b))^2 := by
  sorry

/-- For a complete-pass network sorting every Fin n input with at most C times n log² n comparators, the number of distinct occurring gaps is at least the explicit multiple of log² n given by the inequality. -/
theorem sorting_distinct_gaps {n : ℕ} (hn : 2≤n) (P : List (Pass n))
    (hc : CompleteOn P (Fin n)) (hs : Orders P 1 (Fin n)) {C : ℝ} (hC : 0≤C)
    (hu : (size P:ℝ) ≤ C*n*(log n)^2) :
    (log n)^2 ≤ (6*(exp 1+256*C+1))^2*((gaps P).toFinset.card:ℝ) := by
  sorry

end Network
end Shellsort
