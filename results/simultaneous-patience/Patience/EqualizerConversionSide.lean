module
public import Patience.EqualizerBorder
public import Patience.EqualizerConversionBlock
public import Patience.EqualizerShield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sign selectors and mass in the conversion block
For one side of the game, verify the three signed inner groups and the
distinguished top coordinate. Reversing the outer groups handles the other side. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One if the scalar is strictly positive, zero otherwise. -/
@[expose] public noncomputable def positiveBit (t : ℝ) : Bool := decide (0 < t)

/-- The signed-border factor at an inner index, equal to δ(2b-1). -/
@[expose] public noncomputable def innerFactor (δ : ℝ) (b : Bool) : ℝ := δ * (2 * bitEntry b - 1)

public theorem innerFactor_of_target (δ t : ℝ) (hδ : |δ|=1) :
    innerFactor δ (positiveBit (δ*t)) * t = |t| := by
  by_cases h : 0 < δ*t
  · have he := abs_of_pos h
    rw [abs_mul, hδ, one_mul] at he
    simp [innerFactor, positiveBit, bitEntry, h]; linarith
  · have he := abs_of_nonpos (le_of_not_gt h)
    rw [abs_mul,hδ,one_mul] at he
    simp [innerFactor, positiveBit, bitEntry, h]; linarith

/-- The middle sign is chosen from a sign certificate that works for every
binary subtraction. It compensates for the minus sign in the block solution. -/
public theorem innerFactor_middle (δ s z : ℝ) (hδ : δ*δ = 1) (hs : s*s=1) :
    innerFactor δ (positiveBit (-δ*s)) * (-z) = s*z := by
  rcases mul_self_eq_one_iff.mp hδ with h|h <;>
    rcases mul_self_eq_one_iff.mp hs with g|g <;> subst δ <;> subst s <;>
      norm_num [innerFactor,positiveBit,bitEntry]

/-- A sum of coordinates after the triangular core solve equals the
single bilinear term plus two auxiliary remainders. -/
public theorem joinThree_sum (P : Matrix κ ι ℝ) (t : ι → ℝ) (e f : κ → ℝ) :
    (∑ i, joinThree (P *ᵥ t + e) (-t) f i) =
    (((1 : κ → ℝ) ᵥ* P) - 1) ⬝ᵥ t + (∑ j, e j) + ∑ j, f j := by
  have ht : (∑ j, (P *ᵥ t) j) = ((1 : κ → ℝ) ᵥ* P) ⬝ᵥ t := by
    rw [← dotProduct_mulVec, one_dotProduct]
  simp only [Fintype.sum_sum_type, joinThree, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_dotProduct,
    one_dotProduct, ht]
  ring

omit [Fintype κ] in
public theorem abs_mulVec_binary (R : Matrix κ ι ℝ) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (l : κ) :
    |(R *ᵥ x) l| ≤ absMass (R l) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (R l j))

public theorem abs_sum_mulVec_binary (R : Matrix κ ι ℝ) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |∑ l, (R *ᵥ x) l| ≤ ∑ l, absMass (R l) :=
  (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => abs_mulVec_binary R x hx l)

public theorem abs_sum_transpose_mulVec_binary (R : Matrix κ ι ℝ) (x : κ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : |∑ j, (Rᵀ *ᵥ x) j| ≤ ∑ l, absMass (R l) := by
  calc _ ≤ _ := abs_sum_mulVec_binary Rᵀ x hx
       _ = _ := by simp only [absMass,transpose_apply]; exact Finset.sum_comm

/-- Conversion block solution as displayed for one side; the second side
uses the same three vectors in reverse group order. -/
@[expose] public noncomputable def conversionSide (P : Matrix κ ι ℝ) (B : Matrix ι ι ℝ)
    (v : ι → ℝ) (e f : κ → ℝ) : κ ⊕ (ι ⊕ κ) → ℝ :=
  joinThree (P *ᵥ (B *ᵥ v) + e) (-(B *ᵥ v)) f

variable [DecidableEq ι]

/-- The distinguished coordinate is greater than MT²/4. This consumes the
encoder's aggregate row estimate, not any hypothesis about the resulting
top entry or its sign. -/
public theorem conversion_top_lower (P : Matrix κ ι ℝ) (B : Matrix ι ι ℝ) (v : ι → ℝ)
    (e f : κ → ℝ) (a b : ι) (δ M T γ q : ℝ) (hδ : |δ|=1) (hM : 1 ≤ M)
    (hB : ∀ i j, |B i j| ≤ M) (hab : δ * B a b = M) (hT : 64 ≤ T)
    (hg : T/2 ≤ γ) (hg' : γ ≤ T) (hq : 1 ≤ q)
    (hP : absMass (((1 : κ → ℝ) ᵥ* P) - 1 - Pi.single a γ) ≤ T/16)
    (hv : absMass (v - Pi.single b T) ≤ T/32)
    (he : |∑ j, e j| ≤ 4*T) (hf : |∑ j, f j| ≤ 4*T) :
    M*T^2/4 < δ*((∑ i, conversionSide P B v e f i) - 1/q) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hrec : |1/q| ≤ 1 := by rw [abs_of_pos (one_div_pos.mpr hq'), div_le_iff₀ hq', one_mul]; exact hq
  have herr : |(∑ j, e j) + (∑ j, f j) - 1/q| ≤ 8*T+1 := by
    have h := abs_add_le ((∑ j, e j) + (∑ j, f j)) (-(1/q))
    rw [abs_neg] at h
    rw [sub_eq_add_neg]
    linarith [abs_add_le (∑ j, e j) (∑ j, f j)]
  have top := top_sign_shield B M hM hB a b γ T δ _ hT hg hg' hδ hab _ v hP hv herr
  rw [conversionSide, joinThree_sum]
  linarith only [top]

end Patience
