module
public import Patience.PrimitivePivot
public import Patience.PrimitiveProbability
public import Mathlib.Logic.Equiv.Prod

/-! # Revealing fixed witnesses before testing the other columns (§4) -/

namespace Patience.Primitive.FiniteLaw

/-- Exact finite disintegration using no conditional event of probability zero. -/
public theorem pair_expect {a b : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (ν : FiniteLaw b) (E : a → b → Prop) :
    (pair μ ν).prob (fun x => E x.1 x.2) = ∑ x, μ.weight x * ν.prob (E x) := by
  classical
  unfold prob
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  by_cases h : E x y <;> simp [h,pair]

/-- Quantified averaging with a prefix-dependent finite list. The list depends only
on the first draw; any auxiliary restriction on the first draw may be incorporated
into the list (the empty list is permitted). A first loss observed in a prefix need
not, and should not, be made independent of that prefix. -/
public theorem observed_list_bound {a b k : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (ν : FiniteLaw b) (list : a → Finset k) (m : ℕ)
    (hcard : ∀ x, (list x).card ≤ m) (test : a → k → b → Prop)
    (c : ℝ) (hc : 0 ≤ c) (hf : ∀ x j, j ∈ list x → ν.prob (test x j) ≤ c) :
    (pair μ ν).prob (fun xy => ∃ j ∈ list xy.1, test xy.1 j xy.2) ≤ m*c := by
  classical
  rw [pair_expect μ ν (fun x y => ∃ j ∈ list x, test x j y)]
  have h (x : a) : ν.prob (fun y => ∃ j ∈ list x, test x j y) ≤ m*c := by
    calc
      _ ≤ ∑ j ∈ list x, ν.prob (test x j) :=
        union_bound ν (list x) (test x) _ (fun _ hh => hh)
      _ ≤ ∑ _j ∈ list x, c := Finset.sum_le_sum fun j hj => hf x j hj
      _ = ((list x).card:ℝ)*c := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard x)) hc
  calc
    _ ≤ ∑ x, μ.weight x*(m*c) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
    _ = _ := by rw [← Finset.sum_mul,μ.total,one_mul]

/-- The true product space split at a fixed set of revealed column indices. The
unrevealed draws retain their original independent coordinate laws. -/
public theorem reveal_split {i : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ z, Fintype (a z)] (μ : ∀ z, FiniteLaw (a z)) (S : Finset i)
    (E : (∀ z : {j // j ∈ S}, a z) → (∀ z : {j // j ∉ S}, a z) → Prop) :
    (independent μ).prob (fun x => E (fun j => x j) (fun j => x j)) =
      (pair (independent (fun j : {j // j ∈ S} => μ j))
        (independent (fun j : {j // j ∉ S} => μ j))).prob (fun xy => E xy.1 xy.2) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) a
  unfold prob
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  by_cases he : E (fun j => x j) (fun j => x j)
  · simp only [show (e x).1 = (fun j : {j // j ∈ S} => x j.val) from rfl,show (e x).2 = (fun j : {j // j ∉ S} => x j.val) from rfl,he,ite_true]
    simp only [pair,independent_weight]
    have hh := (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun j => (μ j).weight (x j))).symm
    rw [show Subtype.fintype (fun z => z ∈ S) = Finset.Subtype.fintype S from Subsingleton.elim _ _] at hh
    exact hh
  · simp only [show (e x).1 = (fun j : {j // j ∈ S} => x j.val) from rfl,show (e x).2 = (fun j : {j // j ∉ S} => x j.val) from rfl,he,ite_false]

/-- Fixed witness-choice certificate bound in the original product space. A
candidate identified using the witnesses must pass *every* other independent
column. The cardinality budget is on the revealed candidate list, so the
infinitude of the set of possible primes causes no union over infinitely many primes. -/
public theorem witness_tests_bound {i k : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ z, Fintype (a z)] (μ : ∀ z, FiniteLaw (a z)) (S : Finset i)
    (list : (∀ z : {j // j ∈ S}, a z) → Finset k) (m : ℕ) (hcard : ∀ x, (list x).card ≤ m)
    (test : (∀ z : {j // j ∈ S}, a z) → k → (z : {j // j ∉ S}) → a z → Prop)
    (c : ℝ) (hc : 0 ≤ c) (ht : ∀ x k, k ∈ list x → ∀ z : {j // j ∉ S}, (μ z).prob (test x k z) ≤ c) :
    (independent μ).prob (fun x => ∃ k ∈ list (fun j => x j),
      ∀ j : {j // j ∉ S}, test (fun j => x j) k j (x j)) ≤ m*c^(Fintype.card {j // j ∉ S}) := by
  rw [reveal_split μ S (fun x y => ∃ k ∈ list x, ∀ z, test x k z (y z))]
  apply observed_list_bound (independent (fun j : {j // j ∈ S} => μ j))
    (independent (fun j : {j // j ∉ S} => μ j)) list m hcard
    (fun x k (y : (z : {j // j ∉ S}) → a z) => ∀ z, test x k z (y z))
    (c^(Fintype.card {j // j ∉ S})) (pow_nonneg hc _)
  intro x k hk
  rw [independent_rectangle (fun j : {j // j ∉ S} => μ j) (test x k)]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun z : {j // j ∉ S} => (μ z).prob (test x k z))
    (g := fun _ => c) (fun z _ => Finset.sum_nonneg fun _ _ => by split <;> simp [FiniteLaw.nonneg])
    (fun z _ => ht x k hk z)

end Patience.Primitive.FiniteLaw
