module
public import Patience.Equalizers
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Signed border systems for matrix games
This is the algebraic part of the border identity in §2. The extra index is
`none`; the original square matrix occupies the `some` rows and columns. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι : Type*} [Fintype ι]

/-- Real entry of a binary selector. -/
@[expose] public def bitEntry (b : Bool) : ℝ := if b then 1 else 0

/-- Diagonal sign on the bordering index and on each original index. -/
@[expose] public def borderSign (I : ι → Bool) : Option ι → ℝ
  | none => 1
  | some i => 1 - 2 * bitEntry (I i)

omit [Fintype ι] in
private theorem sign_sq (I : ι → Bool) (i : Option ι) :
    borderSign I i * borderSign I i = 1 := by
  cases i with
  | none => simp [borderSign]
  | some i => cases h : I i <;> norm_num [borderSign, bitEntry, h]

omit [Fintype ι] in
private theorem sign_ne (I : ι → Bool) (i : Option ι) : borderSign I i ≠ 0 := by
  intro h
  have := sign_sq I i
  simp [h] at this

/-- The unsigned matrix with constant border q and inner block qJ-2C. -/
@[expose] public noncomputable def rawBorder (q : ℝ) (C : Matrix ι ι ℝ) :
    Matrix (Option ι) (Option ι) ℝ := fun i j =>
  match i, j with
  | some a, some b => q - 2 * C a b
  | _, _ => q

/-- Signed matrix D from the border identity. -/
@[expose] public noncomputable def signedBorder (q δ : ℝ) (I J : ι → Bool) (C : Matrix ι ι ℝ) :
    Matrix (Option ι) (Option ι) ℝ := fun i j =>
  -δ * borderSign J i * rawBorder q C i j * borderSign I j

/-- Displayed candidate for the inverse applied to the all-ones vector. -/
@[expose] public noncomputable def borderVector (q δ : ℝ) (I : ι → Bool) (z : ι → ℝ) :
    Option ι → ℝ
  | none => δ * ((∑ i, z i) - 1/q)
  | some i => -δ * borderSign I (some i) * z i

private theorem raw_none (q : ℝ) (C : Matrix ι ι ℝ) (u : Option ι → ℝ) :
    (rawBorder q C *ᵥ u) none = q * (u none + ∑ j, u (some j)) := by
  rw [mulVec, dotProduct, Fintype.sum_option]
  change q * u none + ∑ j, q * u (some j) = _
  rw [← Finset.mul_sum, mul_add]

private theorem raw_some (q : ℝ) (C : Matrix ι ι ℝ) (u : Option ι → ℝ) (i : ι) :
    (rawBorder q C *ᵥ u) (some i) =
      (rawBorder q C *ᵥ u) none - 2 * (C *ᵥ (fun j => u (some j))) i := by
  rw [raw_none]
  simp only [mulVec, dotProduct, Fintype.sum_option]
  change q * u none + ∑ j, (q - 2 * C i j) * u (some j) =
    q * (u none + ∑ j, u (some j)) - 2 * ∑ j, C i j * u (some j)
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem signed_action (q δ : ℝ) (I J : ι → Bool) (C : Matrix ι ι ℝ)
    (x : Option ι → ℝ) (i : Option ι) :
    (signedBorder q δ I J C *ᵥ x) i = -δ * borderSign J i *
      (rawBorder q C *ᵥ fun j => borderSign I j * x j) i := by
  simp only [mulVec, dotProduct, signedBorder, Finset.mul_sum, mul_assoc]

/-- An invertible original matrix gives an invertible signed border whenever
the border level and overall sign factor are nonzero. -/
public theorem isUnit_signedBorder [DecidableEq ι] (q δ : ℝ) (hq : q ≠ 0) (hd : δ ≠ 0)
    (I J : ι → Bool) (C : Matrix ι ι ℝ) (hC : IsUnit C) :
    IsUnit (signedBorder q δ I J C) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  let u := fun j => borderSign I j * x j
  let w := fun j => borderSign I j * y j
  have eqr (i : Option ι) : (rawBorder q C *ᵥ u) i = (rawBorder q C *ᵥ w) i := by
    have hh := congrFun h i
    simp only [signed_action] at hh
    exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hd) (sign_ne J i)) hh
  have tail : (fun j => u (some j)) = (fun j => w (some j)) := by
    apply mulVec_injective_iff_isUnit.mpr hC
    funext j
    have hh := eqr (some j)
    rw [raw_some, raw_some, eqr none] at hh
    linarith
  have hu : u = w := by
    funext j
    cases j with
    | some j => exact congrFun tail j
    | none =>
      have hh := eqr none
      rw [raw_none, raw_none] at hh
      have hh' := mul_left_cancel₀ hq hh
      apply add_right_cancel (b := ∑ j, w (some j))
      simpa only [tail] using hh'
  funext j
  exact mul_left_cancel₀ (sign_ne I j) (congrFun hu j)

/-- If Cz=J, the border vector solves the complete signed system, including
the distinguished top coordinate. -/
public theorem signedBorder_mul_borderVector (q δ : ℝ) (hq : q ≠ 0) (hd : δ * δ = 1)
    (I J : ι → Bool) (C : Matrix ι ι ℝ) (z : ι → ℝ)
    (hz : C *ᵥ z = fun j => bitEntry (J j)) :
    signedBorder q δ I J C *ᵥ borderVector q δ I z = 1 := by
  let u := fun j => borderSign I j * borderVector q δ I z j
  have ht : (fun j => u (some j)) = (-δ) • z := by
    funext j
    change borderSign I (some j) * (-δ * borderSign I (some j) * z j) = -δ * z j
    linear_combination (-δ * z j) * sign_sq I (some j)
  have h0 : (rawBorder q C *ᵥ u) none = -δ := by
    rw [raw_none, ht]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simp only [u, borderSign, borderVector, one_mul]
    field_simp
    ring
  funext j
  rw [signed_action]
  change -δ * borderSign J j * (rawBorder q C *ᵥ u) j = 1
  cases j with
  | none => rw [h0]; simpa [borderSign] using hd
  | some j =>
    rw [raw_some, h0, ht, mulVec_smul, hz]
    cases hj : J j <;> simp [borderSign, bitEntry, hj, smul_eq_mul] <;> linarith


omit [Fintype ι] in
public theorem signedBorder_transpose (q δ : ℝ) (I J : ι → Bool) (C : Matrix ι ι ℝ) :
    (signedBorder q δ I J C)ᵀ = signedBorder q δ J I Cᵀ := by
  ext i j
  cases i <;> cases j <;> simp only [Matrix.transpose_apply, signedBorder, rawBorder] <;> ring

/-- Transposing exchanges the two binary selectors and the two candidate
vectors. This verifies the formula for the row as well as the column player. -/
public theorem borderVector_mul_signedBorder (q δ : ℝ) (hq : q ≠ 0) (hd : δ * δ = 1)
    (I J : ι → Bool) (C : Matrix ι ι ℝ) (t : ι → ℝ)
    (ht : Cᵀ *ᵥ t = fun j => bitEntry (I j)) :
    borderVector q δ J t ᵥ* signedBorder q δ I J C = 1 := by
  rw [← mulVec_transpose, signedBorder_transpose]
  exact signedBorder_mul_borderVector q δ hq hd J I Cᵀ t ht

/-- Equality with the manuscript's literal inverse formula. -/
public theorem signedBorder_inverse_one [DecidableEq ι] (q δ : ℝ) (hq : q ≠ 0)
    (hd : δ * δ = 1) (I J : ι → Bool) (C : Matrix ι ι ℝ) (hC : IsUnit C) :
    (signedBorder q δ I J C)⁻¹ *ᵥ 1 =
      borderVector q δ I (C⁻¹ *ᵥ (fun j => bitEntry (J j))) := by
  have hd0 : δ ≠ 0 := fun h => by simp [h] at hd
  have hu := isUnit_signedBorder q δ hq hd0 I J C hC
  apply mulVec_injective_iff_isUnit.mpr hu
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  symm
  apply signedBorder_mul_borderVector q δ hq hd
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC), one_mulVec]

/-- Transposed inverse applied to the all-ones vector. -/
public theorem signedBorder_inverse_transpose_one [DecidableEq ι] (q δ : ℝ) (hq : q ≠ 0)
    (hd : δ * δ = 1) (I J : ι → Bool) (C : Matrix ι ι ℝ) (hC : IsUnit C) :
    ((signedBorder q δ I J C)ᵀ)⁻¹ *ᵥ 1 =
      borderVector q δ J (Cᵀ⁻¹ *ᵥ (fun j => bitEntry (I j))) := by
  rw [signedBorder_transpose]
  exact signedBorder_inverse_one q δ hq hd J I Cᵀ ((isUnit_transpose C).mpr hC)

/-- Being in the integral payoff alphabet, including both endpoints. -/
@[expose] public def IsPayoffGrid {κ : Type*} (q : ℕ) (G : Matrix ι κ ℝ) : Prop :=
  ∀ i j, ∃ a : ℕ, a ≤ q ∧ G i j = (a : ℝ)

omit [Fintype ι] in
public theorem signedBorder_grid (q : ℕ) (δ : ℝ) (hd : δ * δ = 1)
    (I J : ι → Bool) (C : Matrix ι ι ℝ) (hC : IsPayoffGrid q C) :
    IsPayoffGrid q (shiftPayoff q (signedBorder q δ I J C)) := by
  intro i j
  obtain ⟨a, haq, ha⟩ : ∃ a : ℕ, a ≤ q ∧ rawBorder q C i j = (q : ℝ) - 2 * a := by
    cases i with
    | none => exact ⟨0, Nat.zero_le _, by simp [rawBorder]⟩
    | some i =>
      cases j with
      | none => exact ⟨0, Nat.zero_le _, by simp [rawBorder]⟩
      | some j =>
        obtain ⟨a, ha, he⟩ := hC i j
        exact ⟨a, ha, by simp [rawBorder, he]⟩
  have ones (b : ℝ) (hb : b * b = 1) : b = 1 ∨ b = -1 := mul_self_eq_one_iff.mp hb
  have e : signedBorder q δ I J C i j = rawBorder q C i j ∨
      signedBorder q δ I J C i j = -rawBorder q C i j := by
    rcases ones δ hd with hδ | hδ <;> rcases ones _ (sign_sq I j) with hi | hi <;>
      rcases ones _ (sign_sq J i) with hj | hj <;> simp [signedBorder, hδ, hi, hj]
  change ∃ a : ℕ, a ≤ q ∧ ((q : ℝ) + signedBorder q δ I J C i j) / 2 = a
  rcases e with h | h
  · exact ⟨q-a, Nat.sub_le .., by rw [h, ha, Nat.cast_sub haq]; ring⟩
  · exact ⟨a, haq, by rw [h, ha]; ring⟩

/-- The equilibrium clause of the border identity, directly on the original
grid construction. The last two conjuncts specify the minimum positive
probability on each side and witness its attainment. -/
public theorem border_equilibrium [DecidableEq ι] (q : ℕ) (hq : 0 < q)
    (δ : ℝ) (hd : δ * δ = 1) (I J : ι → Bool) (C : Matrix ι ι ℝ)
    (hC : IsUnit C) (hg : IsPayoffGrid q C) :
    let D := signedBorder q δ I J C
    let G := shiftPayoff q D
    let X := borderVector q δ J (Cᵀ⁻¹ *ᵥ fun i => bitEntry (I i))
    let Y := borderVector q δ I (C⁻¹ *ᵥ fun i => bitEntry (J i))
    let Λ := ∑ i, X i
    (∀ i, 1 ≤ X i) → (∃ i, X i = 1) →
    (∀ i, 1 ≤ Y i) → (∃ i, Y i = 1) →
    IsPayoffGrid q G ∧ Λ = ∑ i, Y i ∧
    (∀ x y v, SaddleAt G x y v ↔
      x = normalizeMass X ∧ y = normalizeMass Y ∧ 2 * v - q = Λ⁻¹) ∧
    ((∀ i, Λ⁻¹ ≤ normalizeMass X i) ∧ (∃ i, normalizeMass X i = Λ⁻¹)) ∧
    ((∀ i, Λ⁻¹ ≤ normalizeMass Y i) ∧ (∃ i, normalizeMass Y i = Λ⁻¹)) := by
  intro D G X Y Λ hx hxa hy hya
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hδ : δ ≠ 0 := fun e => by simp [e] at hd
  have hD := isUnit_signedBorder _ δ hq0 hδ I J C hC
  have hX : X ᵥ* D = 1 := by
    apply borderVector_mul_signedBorder _ δ hq0 hd
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose C).mpr hC)), one_mulVec]
  have hY : D *ᵥ Y = 1 := by
    apply signedBorder_mul_borderVector _ δ hq0 hd
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC), one_mulVec]
  have hsum : Λ = ∑ i, Y i := equalizer_mass_eq D X Y hX hY
  refine ⟨signedBorder_grid q δ hd I J C hg, hsum, ?_, normalizeMass_minimum X hx hxa, ?_⟩
  · intro x y v
    rw [saddleAt_shift_iff (q : ℝ) D hD X Y
      (fun i => zero_lt_one.trans_le (hx i)) (fun i => zero_lt_one.trans_le (hy i)) hX hY]
    dsimp only [Λ]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,b,by linarith⟩
  · rw [hsum]
    exact normalizeMass_minimum Y hy hya

end Patience
