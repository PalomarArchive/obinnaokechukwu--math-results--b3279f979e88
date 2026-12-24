module
public import Patience.PrimitiveExperiment
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Pivot estimates for fresh random columns (§4) -/

namespace Patience.Primitive

open Matrix
namespace FiniteLaw

/-- An independent pair of finite samples. -/
@[expose] public noncomputable def pair {a b : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (ν : FiniteLaw b) : FiniteLaw (a × b) where
  weight := fun z => μ.weight z.1 * ν.weight z.2
  nonneg := fun z => mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, ν.total, mul_one, μ.total]

/-- Once the first component is fixed, an event allowing at most one second component
has probability at most the maximum atom of the second law. -/
public theorem fiber_bound {a b : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (ν : FiniteLaw b) (E : a × b → Prop)
    (unique : ∀ x y z, E (x,y) → E (x,z) → y = z)
    (c : ℝ) (hc : 0 ≤ c) (hν : ∀ y, ν.weight y ≤ c) :
    (pair μ ν).prob E ≤ c := by
  classical
  have inner (x : a) :
      (∑ y, if E (x,y) then μ.weight x * ν.weight y else 0) ≤ μ.weight x * c := by
    by_cases he : ∃ y, E (x,y)
    · obtain ⟨y,hy⟩ := he
      rw [Finset.sum_eq_single y, ite_eq_left hy]
      · exact mul_le_mul_of_nonneg_left (hν y) (μ.nonneg x)
      · intro z _ hne
        exact ite_eq_right (fun hz => hne (unique x z y hz hy))
      · simp
    · simp [show ∀ y, ¬ E (x,y) from not_exists.mp he, mul_nonneg (μ.nonneg x) hc]
  change (∑ z : a × b, if E z then μ.weight z.1 * ν.weight z.2 else 0) ≤ c
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun x _ => inner x)).trans_eq (by rw [← Finset.sum_mul, μ.total, one_mul])

/-- A fixed system of affine equations on d fresh biased bits with a nonsingular
pivot block has probability at most (1−u)^d. Arbitrary previously fixed shifts,
signs, and independent nonpivot randomness are allowed. -/
public theorem sparse_pivot_bound {k a : Type} [Field k] [Fintype a] (d : ℕ)
    (V : Matrix (Fin d) (Fin d) k) (hV : V.det ≠ 0) (base delta : Fin d → k)
    (hd : ∀ i, delta i ≠ 0) (μ : FiniteLaw a) (rhs : a → Fin d → k)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (pair μ (independent (fun _ : Fin d => coin u hu (by linarith)))).prob
      (fun z => V *ᵥ (fun i => base i + if z.2 i then delta i else 0) = rhs z.1) ≤ (1-u)^d := by
  have hle : u ≤ 1 := by linarith
  refine fiber_bound _ _ _ ?_ _ (by positivity) ?_
  · intro z x y hx hy
    have he := Matrix.mulVec_injective_of_det_ne_zero hV (hx.trans hy.symm)
    funext i
    have hbit := add_left_cancel (congrFun he i)
    cases h1 : x i <;> cases h2 : y i <;> try rfl
    · have hz : (0 : k) = delta i := by simpa [h1,h2] using hbit
      exact (hd i hz.symm).elim
    · have hz : delta i = 0 := by simpa [h1,h2] using hbit
      exact (hd i hz).elim
  · intro x
    rw [independent_weight]
    calc
      _ ≤ ∏ _i : Fin d, (1-u) := by
        apply Finset.prod_le_prod₀
        · intro i _; exact (coin u hu hle).nonneg _
        · intro i _; rw [coin_weight]; split <;> linarith
      _ = _ := by simp

end FiniteLaw
end Patience.Primitive
