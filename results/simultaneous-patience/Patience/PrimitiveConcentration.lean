module
public import Patience.PrimitiveCharacter
public import Patience.PrimitiveMoments

/-! # Exact scalar-moment form of the subspace estimate -/

namespace Patience.Primitive

open Matrix FiniteLaw

/-- The magnitude of one Bernoulli Fourier factor at frequency z. -/
@[expose] public noncomputable def bernMagnitude {p : ℕ} [NeZero p] (u : ℝ) (z : ZMod p) : ℝ :=
  ‖1-(u:ℂ)+u*ZMod.stdAddChar z‖

public theorem bernMagnitude_le_one {p : ℕ} [NeZero p] (z : ZMod p) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : bernMagnitude u z ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hu, ← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-u)]
  linarith

/-- A genuinely d-dimensional bound: d disjoint-coordinate systems are not assumed
independent events. The characteristic sum and the packing of l bases give a d-th
power of a single scalar l-th moment. -/
public theorem subspace_scalar_moment {p d h l : ℕ} [Fact p.Prime] (hl : 0 < l)
    (shift : Fin d → ZMod p) (C : Matrix (Fin d) (Fin h) (ZMod p))
    (B : Fin l → (Fin d ↪ Fin h))
    (hB : Function.Injective (fun z : Fin l × Fin d => B z.1 z.2))
    (hd : ∀ j, (C.submatrix id (B j)).det ≠ 0) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (bits (Fin h) u hu hu').prob (fun x => sumIncrements shift C x = 0) ≤
      ((∑ z : ZMod p, (bernMagnitude u z)^l)/(p:ℝ))^d := by
  let μ := bits (Fin h) u hu hu'
  let E := fun x => sumIncrements shift C x = 0
  have hpos : 0 ≤ μ.prob E := Finset.sum_nonneg fun x _ => by split <;> simp [μ.nonneg]
  have he := congrArg norm (bernoulli_fourier_identity shift C u hu hu')
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hm : (p:ℝ)^d * μ.prob E ≤ ∑ a : Fin d → ZMod p, ∏ j, bernMagnitude u (a ⬝ᵥ C.col j) := by
    calc
      _ = ‖(p:ℂ)^d * (μ.prob E : ℂ)‖ := by
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
      _ = _ := he
      _ ≤ _ := (norm_sum_le ..).trans_eq (by
        simp [bernMagnitude,ZMod.stdAddChar_apply])
  have hupp := hm.trans (disjoint_basis_moment hl C B hB hd (bernMagnitude u)
    (fun _ => norm_nonneg _) (fun z => bernMagnitude_le_one z u hu hu'))
  rw [div_pow,le_div_iff₀ (pow_pos hp _)]
  simpa [mul_comm] using hupp

end Patience.Primitive
