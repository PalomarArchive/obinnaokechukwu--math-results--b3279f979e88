module
public import Patience.PrimitiveAtoms
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp

/-! # Character orthogonality and the independent-bit concentration identity (§4) -/

namespace Patience.Primitive
open FiniteLaw Matrix
open scoped BigOperators

private theorem char_sum {p : ℕ} [NeZero p] {i : Type} (s : Finset i) (v : i → ZMod p) :
    ZMod.stdAddChar (∑ j ∈ s, v j) = ∏ j ∈ s, ZMod.stdAddChar (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert,Finset.prod_insert,hj,AddChar.map_add_eq_mul,ih]

/-- The unnormalized character average on the full d-dimensional vector space detects
zero exactly. This is the vector identity, including d=0. -/
public theorem character_zero_indicator {p d : ℕ} [NeZero p] (v : Fin d → ZMod p) :
    (∑ a : Fin d → ZMod p, ZMod.stdAddChar (a ⬝ᵥ v)) =
      if v = 0 then (p:ℂ)^d else 0 := by
  classical
  simp only [dotProduct,char_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => ZMod p) (fun i t => ZMod.stdAddChar (t * v i))]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases hv : v=0
  · simp [hv]
  · obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h; exact hv (funext h)
    rw [ite_eq_right hv, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

/-- Sampled vector, expressed as a fixed shift plus d-dimensional column increments.
Changing signs of increments is allowed. -/
@[expose] public def sumIncrements {p d h : ℕ} (shift : Fin d → ZMod p)
    (C : Matrix (Fin d) (Fin h) (ZMod p)) (x : Fin h → Bool) : Fin d → ZMod p :=
  shift + ∑ j, if x j then C.col j else 0

private theorem char_sumIncrements {p d h : ℕ} [NeZero p] (shift a : Fin d → ZMod p)
    (C : Matrix (Fin d) (Fin h) (ZMod p)) (x : Fin h → Bool) :
    ZMod.stdAddChar (a ⬝ᵥ sumIncrements shift C x) =
      ZMod.stdAddChar (a ⬝ᵥ shift) *
        ∏ j, (if x j then ZMod.stdAddChar (a ⬝ᵥ C.col j) else 1) := by
  rw [sumIncrements, dotProduct_add,AddChar.map_add_eq_mul]
  congr 1
  rw [dotProduct_sum,char_sum]
  apply Finset.prod_congr rfl
  intro j _
  cases x j <;> simp

/-- The exact complex characteristic function of the independent coordinate draw. -/
public theorem bernoulli_character_factor {p d h : ℕ} [NeZero p] (shift a : Fin d → ZMod p)
    (C : Matrix (Fin d) (Fin h) (ZMod p)) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∑ x, ((bits (Fin h) u hu hu').weight x : ℂ) * ZMod.stdAddChar (a ⬝ᵥ sumIncrements shift C x)) =
      ZMod.stdAddChar (a ⬝ᵥ shift) * ∏ j, (1-(u:ℂ) + u*ZMod.stdAddChar (a ⬝ᵥ C.col j)) := by
  simp only [bits,independent_weight,Complex.ofReal_prod,char_sumIncrements]
  calc
    _ = ZMod.stdAddChar (a ⬝ᵥ shift) *
        ∑ x : Fin h → Bool, ∏ j,
          (((coin u hu hu').weight (x j) : ℂ) * (if x j then ZMod.stdAddChar (a ⬝ᵥ C.col j) else 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.prod_mul_distrib]; ring
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin h => Bool) (fun (j : Fin h) (b : Bool) =>
        ((coin u hu hu').weight b : ℂ) * (if b then ZMod.stdAddChar (a ⬝ᵥ C.col j) else 1))]
      congr 1
      apply Finset.prod_congr rfl; intro j _
      simp [coin_weight,add_comm]

/-- Fourier formula for the probability of hitting zero; the normalization and
the entire shift are explicit. -/
public theorem bernoulli_fourier_identity {p d h : ℕ} [NeZero p] (shift : Fin d → ZMod p)
    (C : Matrix (Fin d) (Fin h) (ZMod p)) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (p:ℂ)^d * (((bits (Fin h) u hu hu').prob (fun x => sumIncrements shift C x = 0)) : ℂ) =
      ∑ a : Fin d → ZMod p, ZMod.stdAddChar (a ⬝ᵥ shift) *
        ∏ j, (1-(u:ℂ)+u*ZMod.stdAddChar (a ⬝ᵥ C.col j)) := by
  classical
  simp only [← bernoulli_character_factor shift _ C u hu hu']
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,character_zero_indicator]
  unfold FiniteLaw.prob
  rw [Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : sumIncrements shift C x = 0 <;> simp [he,mul_comm]

end Patience.Primitive
