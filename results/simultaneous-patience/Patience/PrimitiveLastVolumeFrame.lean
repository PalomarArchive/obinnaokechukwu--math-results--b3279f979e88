module
public import Patience.PrimitiveSmallBall
public import Patience.UpperDet
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A normal coordinate system after any finite prefix -/
open Matrix Module
open scoped Matrix BigOperators
namespace Patience.Primitive

/-- The prefix need not have full rank. Choose d orthonormal annihilating
rows whenever its column count leaves at least d free dimensions. -/
public theorem last_normal_frame {h j d : ℕ} (A : Matrix (Fin h) (Fin j) ℝ) (hd : j+d≤h) :
    ∃ U : Matrix (Fin d) (Fin h) ℝ, U*Uᵀ=1 ∧ U*A=0 := by
  classical
  let v (i : Fin j) : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 (A.col i)
  let V := Submodule.span ℝ (Set.range v)
  have hd1 : finrank ℝ V≤j := by
    apply (finrank_span_le_card (Set.range v)).trans
    simpa only [Set.toFinset_card,Fintype.card_fin] using Fintype.card_range_le v
  have hd2 := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hd2
  have he : d≤finrank ℝ Vᗮ := by omega
  let b := stdOrthonormalBasis ℝ Vᗮ
  let w (i : Fin d) : Vᗮ := b (Fin.castLE he i)
  have hw : Orthonormal ℝ w := b.orthonormal.comp _ (Fin.castLE_injective he)
  let U : Matrix (Fin d) (Fin h) ℝ := Matrix.of fun i t => ((w i : Vᗮ) : EuclideanSpace ℝ (Fin h)) t
  refine ⟨U,?_,?_⟩
  · ext i j
    have hj := orthonormal_iff_ite.mp hw j i
    rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct] at hj
    change (∑ t,(w i : EuclideanSpace ℝ (Fin h)) t * (w j : EuclideanSpace ℝ (Fin h)) t) = _
    by_cases h : i=j
    · subst j; simpa [Matrix.one_apply,dotProduct] using hj
    · simpa [Matrix.one_apply,dotProduct,h,Ne.symm h] using hj
  · ext i c
    have hj := (V.mem_orthogonal _).1 (w i).property (v c) (Submodule.subset_span (Set.mem_range_self c))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hj
    simpa only [U,v,Matrix.mul_apply,Matrix.of_apply,Matrix.zero_apply,WithLp.ofLp_toLp,
      star_trivial,dotProduct,Matrix.col,Matrix.transpose_apply] using hj

/-- Each successful normal-coordinate test supplies one certifying *unit*
row. This is just normalization inside those orthonormal coordinates. -/
public theorem last_unit_row {h d j : ℕ} (U : Matrix (Fin d) (Fin h) ℝ) (hu : U*Uᵀ=1)
    (A : Matrix (Fin h) (Fin j) ℝ) (ha : U*A=0) (z : Fin h→ℝ)
    (δ : ℝ) (hd : 0<δ) (hz : δ^2≤∑ i,(U *ᵥ z) i^2) :
    ∃ w : Fin h→ℝ, w ⬝ᵥ w=1 ∧ w ᵥ* A=0 ∧ δ≤w ⬝ᵥ z := by
  let u := U *ᵥ z
  let a := Real.sqrt (u ⬝ᵥ u)
  have he : u ⬝ᵥ u=∑ i,(U *ᵥ z) i^2 := by simp [u,dotProduct,sq]
  have ha0 : 0<a := Real.sqrt_pos.mpr (he ▸ lt_of_lt_of_le (sq_pos_of_pos hd) hz)
  have ha2 : a^2=u ⬝ᵥ u := Real.sq_sqrt (he ▸ (sq_nonneg δ).trans hz)
  have had : δ≤a := Real.le_sqrt_of_sq_le (he ▸ hz)
  let b := a⁻¹ • u
  let w := b ᵥ* U
  have hb : b ⬝ᵥ b=1 := by
    rw [show b=a⁻¹ • u by rfl,smul_dotProduct,dotProduct_smul,←ha2]; dsimp; field_simp
  refine ⟨w,?_,?_,?_⟩
  · change (b ᵥ* U) ⬝ᵥ (b ᵥ* U) = 1
    conv_lhs => rhs; rw [←mulVec_transpose]
    rw [←dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec,hb]
  · change (b ᵥ* U) ᵥ* A=0; rw [vecMul_vecMul,ha,vecMul_zero]
  · change δ≤(b ᵥ* U) ⬝ᵥ z
    rw [←dotProduct_mulVec,show U *ᵥ z=u from rfl,show b=a⁻¹ • u from rfl,smul_dotProduct,←ha2]
    change δ≤a⁻¹*a^2; convert had using 1; field_simp

end Patience.Primitive
