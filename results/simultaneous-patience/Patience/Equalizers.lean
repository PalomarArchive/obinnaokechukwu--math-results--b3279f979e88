module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Positive equalizers in zero-sum matrix games
The row player maximizes and the column player minimizes. The border identity
of §2 uses a pair of positive solutions of a matrix and its transpose. -/

open Matrix
open scoped Matrix BigOperators

namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Probability vector on the finite action set. -/
@[expose] public def IsMixed (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- The row player's lower bound against every pure column. -/
@[expose] public def RowGuarantee (G : Matrix ι κ ℝ) (x : ι → ℝ) (v : ℝ) : Prop :=
  ∀ j, v ≤ (x ᵥ* G) j

/-- The column player's upper bound against every pure row. -/
@[expose] public def ColGuarantee (G : Matrix ι κ ℝ) (y : κ → ℝ) (v : ℝ) : Prop :=
  ∀ i, (G *ᵥ y) i ≤ v

/-- A pair of strategies and a common security level. By linearity the pure
opponent inequalities also apply to mixed opponents. -/
@[expose] public def SaddleAt (G : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ RowGuarantee G x v ∧ ColGuarantee G y v

/-- Normalize by total mass; all uses below have strictly positive total mass. -/
@[expose] public noncomputable def normalizeMass (x : ι → ℝ) : ι → ℝ :=
  (∑ i, x i)⁻¹ • x

/-- Affine change from the signed matrix D to the payoff grid. -/
@[expose] public noncomputable def shiftPayoff (q : ℝ) (D : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun i j => (q + D i j) / 2

/-- Weak duality, proved directly from the pure-reply inequalities. -/
public theorem guarantee_le {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v w : ℝ}
    (hx : IsMixed x) (hy : IsMixed y) (hr : RowGuarantee G x v)
    (hc : ColGuarantee G y w) : v ≤ w := by
  calc
    v = ∑ j, v * y j := by rw [← Finset.mul_sum, hy.2, mul_one]
    _ ≤ (x ᵥ* G) ⬝ᵥ y := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (hy.1 j)
    _ = x ⬝ᵥ (G *ᵥ y) := (dotProduct_mulVec ..).symm
    _ ≤ ∑ i, x i * w := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hx.1 i)
    _ = w := by rw [← Finset.sum_mul, hx.2, one_mul]

public theorem equalizer_mass_eq (D : Matrix ι κ ℝ) (X : ι → ℝ) (Y : κ → ℝ)
    (hXD : X ᵥ* D = 1) (hDY : D *ᵥ Y = 1) : ∑ i, X i = ∑ j, Y j := by
  simpa only [hXD, hDY, dotProduct_one, one_dotProduct] using dotProduct_mulVec X D Y

public theorem normalizeMass_isMixed [Nonempty ι] (X : ι → ℝ) (hX : ∀ i, 0 < X i) :
    IsMixed (normalizeMass X) := by
  have h : 0 < ∑ i, X i := Finset.sum_pos (fun i _ => hX i) Finset.univ_nonempty
  constructor
  · exact fun i => mul_nonneg (inv_pos.mpr h).le (hX i).le
  · change ∑ i, (∑ j, X j)⁻¹ * X i = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ h.ne']

public theorem normalizeMass_pos [Nonempty ι] (X : ι → ℝ) (hX : ∀ i, 0 < X i) (i : ι) :
    0 < normalizeMass X i :=
  mul_pos (inv_pos.mpr (Finset.sum_pos (fun j _ => hX j) Finset.univ_nonempty)) (hX i)

omit [Fintype κ] in
public theorem vecMul_shiftPayoff (q : ℝ) (D : Matrix ι κ ℝ) (x : ι → ℝ) (hx : IsMixed x)
    (j : κ) : (x ᵥ* shiftPayoff q D) j = (q + (x ᵥ* D) j) / 2 := by
  change (∑ i, x i * ((q + D i j) / 2)) = (q + ∑ i, x i * D i j) / 2
  simp_rw [div_eq_mul_inv, ← mul_assoc, mul_add]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, one_mul]

omit [Fintype ι] in
public theorem shiftPayoff_mulVec (q : ℝ) (D : Matrix ι κ ℝ) (y : κ → ℝ) (hy : IsMixed y)
    (i : ι) : (shiftPayoff q D *ᵥ y) i = (q + (D *ᵥ y) i) / 2 := by
  change (∑ j, ((q + D i j) / 2) * y j) = (q + ∑ j, D i j * y j) / 2
  simp_rw [div_mul_eq_mul_div₀, div_eq_mul_inv, add_mul]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hy.2, mul_one]

private theorem tight_of_lower {a z : ι → ℝ} {v : ℝ} (hz : ∀ i, 0 < z i)
    (ha : ∀ i, v ≤ a i) (hs : a ⬝ᵥ z = v * ∑ i, z i) (i : ι) : a i = v := by
  have he : ∑ j, (a j - v) * z j = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr hs
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (sub_nonneg.mpr (ha j)) (hz j).le)).mp he i
      (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (hz i).ne')

private theorem tight_of_upper {a z : ι → ℝ} {v : ℝ} (hz : ∀ i, 0 < z i)
    (ha : ∀ i, a i ≤ v) (hs : z ⬝ᵥ a = (∑ i, z i) * v) (i : ι) : a i = v := by
  have he : ∑ j, z j * (v - a j) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr hs.symm
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hz j).le (sub_nonneg.mpr (ha j)))).mp he i
      (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hz i).ne')).symm

/-- Positive two-sided equalizers identify all equilibrium strategies and the
value of the shifted game. -/
public theorem saddleAt_shift_iff [DecidableEq ι] [Nonempty ι]
    (q : ℝ) (D : Matrix ι ι ℝ) (hD : IsUnit D) (X Y : ι → ℝ)
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i)
    (hXD : X ᵥ* D = 1) (hDY : D *ᵥ Y = 1)
    (x y : ι → ℝ) (v : ℝ) :
    SaddleAt (shiftPayoff q D) x y v ↔
      x = normalizeMass X ∧ y = normalizeMass Y ∧ v = (q + (∑ i, X i)⁻¹) / 2 := by
  let c := (∑ i, X i)⁻¹
  let w := (q + c) / 2
  have hsum := equalizer_mass_eq D X Y hXD hDY
  have hmass : 0 < ∑ i, X i := Finset.sum_pos (fun i _ => hX i) Finset.univ_nonempty
  have hnx := normalizeMass_isMixed X hX
  have hny := normalizeMass_isMixed Y hY
  have hr (j : ι) : (normalizeMass X ᵥ* D) j = c := by
    rw [normalizeMass, smul_vecMul, hXD]
    simp [c]
  have hc (i : ι) : (D *ᵥ normalizeMass Y) i = c := by
    rw [normalizeMass, mulVec_smul, hDY, ← hsum]
    simp [c]
  have row : RowGuarantee (shiftPayoff q D) (normalizeMass X) w := fun j =>
    le_of_eq (by simp only [vecMul_shiftPayoff q D _ hnx, hr, w])
  have col : ColGuarantee (shiftPayoff q D) (normalizeMass Y) w := fun i =>
    le_of_eq (by rw [shiftPayoff_mulVec q D _ hny, hc])
  constructor
  · rintro ⟨hx, hy, hxv, hyv⟩
    have hv : v = w := le_antisymm (guarantee_le hx hny hxv col) (guarantee_le hnx hy row hyv)
    subst v
    have hxD (j : ι) : c ≤ (x ᵥ* D) j := by
      have hh := hxv j
      rw [vecMul_shiftPayoff q D _ hx] at hh
      dsimp only [w] at hh
      linarith
    have hyD (i : ι) : (D *ᵥ y) i ≤ c := by
      have hh := hyv i
      rw [shiftPayoff_mulVec q D _ hy] at hh
      dsimp only [w] at hh
      linarith
    have hxpair : (x ᵥ* D) ⬝ᵥ Y = c * ∑ i, Y i := by
      rw [← dotProduct_mulVec, hDY, dotProduct_one, hx.2, ← hsum]
      exact (inv_mul_cancel₀ hmass.ne').symm
    have hypair : X ⬝ᵥ (D *ᵥ y) = (∑ i, X i) * c := by
      rw [dotProduct_mulVec, hXD, one_dotProduct, hy.2]
      exact (mul_inv_cancel₀ hmass.ne').symm
    exact ⟨vecMul_injective_iff_isUnit.mpr hD (funext fun j =>
        (tight_of_lower hY hxD hxpair j).trans (hr j).symm),
      mulVec_injective_iff_isUnit.mpr hD (funext fun i =>
        (tight_of_upper hX hyD hypair i).trans (hc i).symm), rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨hnx,hny,row,col⟩

/-- If the least unnormalized coordinate is one, the normalized minimum
is exactly the reciprocal of the total mass, including an attaining action. -/
public theorem normalizeMass_minimum [Nonempty ι] (X : ι → ℝ)
    (h : ∀ i, 1 ≤ X i) (ha : ∃ i, X i = 1) :
    (∀ i, (∑ j, X j)⁻¹ ≤ normalizeMass X i) ∧
    (∃ i, normalizeMass X i = (∑ j, X j)⁻¹) := by
  have hpos : 0 < ∑ j, X j :=
    Finset.sum_pos (fun i _ => lt_of_lt_of_le zero_lt_one (h i)) Finset.univ_nonempty
  constructor
  · intro i
    change (∑ j, X j)⁻¹ ≤ (∑ j, X j)⁻¹ * X i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h i) (inv_pos.mpr hpos).le
  · obtain ⟨i, hi⟩ := ha
    exact ⟨i, by change _ * X i = _; rw [hi, mul_one]⟩

end Patience
