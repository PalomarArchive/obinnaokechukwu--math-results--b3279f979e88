module
public import Patience.PrimitiveSeparation
public import Patience.PrimitiveIID
import Mathlib.Logic.Equiv.Set

/-! # The end-of-volume small-ball estimate for each fresh integer column -/

namespace Patience.Primitive

open Matrix FiniteLaw

/-- Independent integer coordinates with largest atom p: entering a tube of radius
1/(3h) about a codimension-d space costs at most p^d. The matrix U gives an
orthonormal basis of the normal space as its rows. -/
public theorem fresh_column_small_ball {a : Type} [Fintype a] {h d : ℕ} (hh : 0 < h)
    (U : Matrix (Fin d) (Fin h) ℝ) (hu : U*Uᵀ = 1) (μ : FiniteLaw a) (code : a ↪ ℤ)
    (p : ℝ) (hp : 0 ≤ p) (hμ : ∀ x, μ.weight x ≤ p) :
    (independent (fun _ : Fin h => μ)).prob
      (fun x => (∑ i, (U.mulVec (fun j => (code (x j) : ℝ)) i)^2) < 1/(9*(h:ℝ)^2)) ≤ p^d := by
  classical
  obtain ⟨f,_,hsep⟩ := exists_separating_pivot hh U hu
  let T := Set.range f
  let b := (Tᶜ : Set (Fin h))
  let e : (Fin d ⊕ b) ≃ Fin h :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl T)
  have he (k : Fin d) : e (.inl k) = f k := rfl
  let V := U.submatrix id f
  let off (y : b → a) (i : Fin d) := ∑ j : b, U i (e (.inr j)) * (code (y j) : ℝ)
  have hs (x : Fin d → a) (y : b → a) :
      U *ᵥ (fun l => (code (((Sum.elim x y) ∘ e.symm) l) : ℝ)) =
        V *ᵥ (fun j => (code (x j) : ℝ)) + off y := by
    ext i
    unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp (fun l => U i l * (code (((Sum.elim x y) ∘ e.symm) l) : ℝ))]
    simp [Fintype.sum_sum_type,he,V,off]
  refine (iid_pivot_fiber μ e p hp hμ _ ?_).trans_eq (by rw [Fintype.card_fin])
  intro y x z hx hz
  have hx' := hsep (off y) (fun i => code (x i)) (fun i => code (z i))
  rw [hs] at hx hz
  have hj := hx' hx hz
  exact funext fun i => code.injective (congrFun hj i)

/-- In the binary phase the single-column bound is 2^{-d}. -/
public theorem binary_column_small_ball {h d : ℕ} (hh : 0 < h)
    (U : Matrix (Fin d) (Fin h) ℝ) (hu : U*Uᵀ = 1) :
    (independent (fun _ : Fin h => coin (1/2) (by norm_num) (by norm_num))).prob
      (fun x => (∑ i, (U.mulVec (fun j => if x j then (1:ℝ) else 0) i)^2) < 1/(9*(h:ℝ)^2)) ≤ (1/2:ℝ)^d := by
  let code : Bool ↪ ℤ := ⟨fun z => if z then 1 else 0, by intro x y; cases x <;> cases y <;> simp⟩
  have hb := fresh_column_small_ball hh U hu (coin (1/2) (by norm_num) (by norm_num)) code
    (1/2) (by norm_num) (fun x => by cases x <;> norm_num [coin_weight])
  have he (z : Bool) : (code z : ℝ) = if z then 1 else 0 := by
    cases z
    · change ((0 : ℤ) : ℝ) = 0; norm_num
    · change ((1 : ℤ) : ℝ) = 1; norm_num
  simpa only [he] using hb

/-- In the final phase with entries 0,…,h²⁰−1 the bound is h^{-20d}. -/
public theorem wide_column_small_ball {h d : ℕ} (hh : 0 < h)
    (U : Matrix (Fin d) (Fin h) ℝ) (hu : U*Uᵀ = 1) :
    (independent (fun _ : Fin h => uniformFin (h^20) (Nat.pow_pos hh))).prob
      (fun x => (∑ i, (U.mulVec (fun j => ((x j).val : ℝ)) i)^2) < 1/(9*(h:ℝ)^2)) ≤
      ((h:ℝ)⁻¹)^(20*d) := by
  let code : Fin (h^20) ↪ ℤ := ⟨fun x => (x.val:ℤ), fun _ _ he => Fin.ext (Int.ofNat_inj.mp he)⟩
  have hb := fresh_column_small_ball hh U hu (uniformFin (h^20) (Nat.pow_pos hh)) code
    ((h:ℝ)^20)⁻¹ (by positivity) (fun x => by simp [uniformFin])
  have he (z : Fin (h^20)) : (code z : ℝ) = (z.val : ℝ) := by change ((z.val : ℤ) : ℝ) = _; simp
  simpa [he,pow_mul] using hb

end Patience.Primitive
