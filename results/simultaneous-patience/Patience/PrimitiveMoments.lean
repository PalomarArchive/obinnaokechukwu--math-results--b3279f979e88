module
public import Patience.PrimitiveDisjoint
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.MeanInequalities

/-! # Moment bound from disjoint column bases (§4) -/

namespace Patience.Primitive

open Matrix

private theorem equal_weight_amgm {l : ℕ} (hl : 0 < l) (v : Fin l → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∏ j, v j ≤ (∑ j, (v j)^l)/(l:ℝ) := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  have hh := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin l))
    (fun _ => (l:ℝ)⁻¹) (fun j => (v j)^l) (fun _ _ => by positivity)
    (by simp [hp.ne']) (fun i _ => pow_nonneg (hv i) _)
  have hpow (i : Fin l) : ((v i)^l)^((l:ℝ)⁻¹) = v i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (hv i),mul_inv_cancel₀ hp.ne',Real.rpow_one]
  simpa only [hpow,← Finset.mul_sum,div_eq_inv_mul] using hh

/-- A product of factors in [0,1] over h columns, summed over all modular normals.
Every selected basis identifies that sum with the same scalar l-th moment; equal-weight
AM–GM suffices because the basis moments are identical. -/
public theorem disjoint_basis_moment {p d h l : ℕ} [Fact p.Prime] (hl : 0 < l)
    (U : Matrix (Fin d) (Fin h) (ZMod p)) (B : Fin l → (Fin d ↪ Fin h))
    (hB : Function.Injective (fun z : Fin l × Fin d => B z.1 z.2))
    (hd : ∀ j, (U.submatrix id (B j)).det ≠ 0) (g : ZMod p → ℝ)
    (hg : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) :
    (∑ a : Fin d → ZMod p, ∏ j, g (a ⬝ᵥ U.col j)) ≤
      (∑ t : ZMod p, (g t)^l)^d := by
  classical
  let e : Fin l × Fin d ↪ Fin h := ⟨_,hB⟩
  let f (a : Fin d → ZMod p) (b : Fin l) := ∏ i : Fin d, g (a ⬝ᵥ U.col (B b i))
  have hf (a b) : 0 ≤ f a b := Finset.prod_nonneg fun _ _ => hg _
  have hcut (a : Fin d → ZMod p) :
      (∏ j, g (a ⬝ᵥ U.col j)) ≤ ∏ b, f a b := by
    have h := Finset.prod_anti_set_of_le_one₀ (fun j => hg (a ⬝ᵥ U.col j))
      (fun j => hg1 _) (Finset.subset_univ (Finset.univ.map e))
    simpa [e,f,Finset.prod_map,Fintype.prod_prod_type] using h
  have hmoment (b : Fin l) : (∑ a, (f a b)^l) = (∑ t, (g t)^l)^d := by
    let V := U.submatrix id (B b)
    have hinj : Function.Injective (fun a : Fin d → ZMod p => a ᵥ* V) :=
      Matrix.vecMul_injective_iff.mpr (Matrix.linearIndependent_rows_of_det_ne_zero (hd b))
    let equiv := Equiv.ofBijective (fun a : Fin d → ZMod p => a ᵥ* V)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩)
    calc
      _ = ∑ a, ∏ i, ((g ((equiv a) i))^l) := by
        apply Finset.sum_congr rfl; intro a _
        rw [show f a b = (∏ i, g ((equiv a) i)) from rfl,Finset.prod_pow]
      _ = ∑ a : Fin d → ZMod p, ∏ i, (g (a i))^l := equiv.sum_comp (fun a => ∏ i, (g (a i))^l)
      _ = _ := by rw [Fintype.sum_pow (fun t : ZMod p => (g t)^l) d]
  calc
    _ ≤ ∑ a, (∑ b, (f a b)^l)/(l:ℝ) := Finset.sum_le_sum fun a _ =>
      (hcut a).trans (equal_weight_amgm hl _ (hf a))
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_comm]
      simp [hmoment, Nat.ne_of_gt hl]

end Patience.Primitive
