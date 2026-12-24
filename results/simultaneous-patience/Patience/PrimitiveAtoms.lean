module
public import Patience.PrimitiveProbability
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Pow

/-! # Anti-concentration from the zero-change and one-change outcomes (§4) -/

namespace Patience.Primitive.FiniteLaw

private theorem prob_le_omit {a b : Type} [Fintype a] [Fintype b] (μ : FiniteLaw a)
    (E : a → Prop) (f : b ↪ a) (hf : ∀ j, ¬E (f j)) :
    μ.prob E ≤ 1 - ∑ j, μ.weight (f j) := by
  classical
  have hc : μ.prob E + μ.prob (fun x => ¬E x) = 1 := by
    unfold prob; rw [← Finset.sum_add_distrib,← μ.total]
    apply Finset.sum_congr rfl; intro x _; by_cases hx : E x <;> simp [hx]
  have hu : (∑ j, μ.weight (f j)) ≤ μ.prob (fun x => ¬E x) := by
    unfold prob
    calc
      _ = ∑ x ∈ Finset.univ.map f, if ¬E x then μ.weight x else 0 := by simp [hf]
      _ ≤ ∑ x, if ¬E x then μ.weight x else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => by split <;> simp [μ.nonneg])
      _ = _ := by apply Finset.sum_congr rfl; intro x _; by_cases hx : E x <;> simp [hx]
  linarith

/-- The law of a list of independent equally biased bits. -/
@[expose] public noncomputable def bits (i : Type) [Fintype i] [DecidableEq i]
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :=
  independent (fun _ : i => coin u hu hu')

private def singleBit {i : Type} [DecidableEq i] (j : i) : i → Bool :=
  fun k => decide (k = j)

private theorem singleBit_injective {i : Type} [DecidableEq i] : Function.Injective (singleBit (i := i)) := by
  intro a b hab
  have := congrFun hab a
  simpa [singleBit] using this.symm

private theorem weight_singleBit {i : Type} [Fintype i] [DecidableEq i]
    (j : i) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (bits i u hu hu').weight (singleBit j) = u*(1-u)^(Fintype.card i-1) := by
  rw [bits, independent_weight]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [coin_weight, singleBit,decide_eq_true_eq]
  simp only [ite_true]
  have e : ∀ k ∈ (Finset.univ.erase j), (if k = j then u else 1-u) = 1-u := by
    intro k hk; simp [(Finset.mem_erase.mp hk).1]
  rw [Finset.prod_congr rfl e]
  simp [Finset.card_erase_of_mem, mul_comm]

/-- A nontrivial sum of independent Bernoulli increments over ANY additive commutative
group cannot concentrate at one atom. When r u≤1/2 the loss is at least r u/2. This
does not require ratios of field coefficients and thus includes the characteristic-two case. -/
public theorem local_atom_bound {i G : Type} [Fintype i] [DecidableEq i] [AddCommGroup G]
    (c : i → G) (hc : ∀ j, c j ≠ 0) (a : G)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (small : Fintype.card i * u ≤ 1/2) :
    (bits i u hu hu').prob (fun x => (∑ j, if x j then c j else 0) = a) ≤
      1 - Fintype.card i*u/2 := by
  classical
  let μ := bits i u hu hu'
  let E := fun x : i → Bool => (∑ j, if x j then c j else 0) = a
  have hstay (n : ℕ) (hn : n ≤ Fintype.card i) : 1/2 ≤ (1-u)^n := by
    have h := one_add_mul_le_pow (a := -u) (by linarith : -2 ≤ -u) n
    have hnu : (n:ℝ)*u ≤ Fintype.card i*u := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hu
    rw [← sub_eq_add_neg] at h
    linarith
  change μ.prob E ≤ _
  by_cases ha : a = 0
  · let e : i ↪ (i → Bool) := ⟨singleBit,singleBit_injective⟩
    have hh (j : i) : ¬E (e j) := by simp [e,E,singleBit,ha,hc j]
    have hp := prob_le_omit μ E e hh
    have hm : ∑ j, μ.weight (e j) = Fintype.card i * (u*(1-u)^(Fintype.card i-1)) := by
      simp [μ,e,weight_singleBit]
    rw [hm] at hp
    have hth := hstay (Fintype.card i-1) (Nat.sub_le ..)
    have hct : 0 ≤ (Fintype.card i : ℝ)*u := by positivity
    nlinarith [mul_nonneg hct (sub_nonneg.mpr hth)]
  · let e : Unit ↪ (i → Bool) := ⟨fun _ _ => false, fun _ _ _ => Subsingleton.elim ..⟩
    have hh (j : Unit) : ¬E (e j) := by simpa [e,E] using Ne.symm ha
    have hp := prob_le_omit μ E e hh
    have hm : ∑ j, μ.weight (e j) = (1-u)^Fintype.card i := by
      simp [μ,e,bits,independent_weight,coin_weight]
    rw [hm] at hp
    linarith [hstay _ le_rfl]

end Patience.Primitive.FiniteLaw
