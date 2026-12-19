module

public import AdderBounds.Mode
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Lower logarithm certificates
Each odd term is rounded down separately. A reciprocal provides an
upper bound, so no remainder estimate is needed.
-/
noncomputable section
namespace AdderBounds.Graph.Config
def scale : ℕ := 1000000000000000
def trunc (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => trunc u v i + (2 * scale * (u-v)^(2*i+1)) / ((u+v)^(2*i+1) * (2*i+1))
def cert (u v r : ℕ) := 6931471808*r ≤ 10000000000*trunc u v 12
open Finset
private lemma floor_le (x y : ℕ) (hy : 0 < y) :
    ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hy)).mpr
  exact_mod_cast Nat.div_mul_le_self x y

private lemma trunc_lower {u v : ℕ} (n : ℕ) (hv : 0 < v) (hu : v ≤ u) :
    let z := ((u:ℝ)-v)/(u+v)
    (trunc u v n : ℝ) ≤ 2*scale * ∑ i ∈ range n, z^(2*i+1)/(2*i+1) := by
  intro z
  induction n with
  | zero => simp [trunc]
  | succ i ih =>
    rw [sum_range_succ, mul_add, trunc, Nat.cast_add]
    apply add_le_add ih
    apply le_trans (floor_le _ _ (by positivity))
    simp only [z, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hu]
    rw [div_pow, div_div, mul_div_assoc]

private lemma trunc_log {u v : ℕ} (hv : 0 < v) (hu : v ≤ u) :
    (trunc u v 12 : ℝ) ≤ scale * Real.log ((u:ℝ)/v) := by
  let z := ((u:ℝ)-v)/(u+v)
  have hv' : (0:ℝ)<v := Nat.cast_pos.mpr hv
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hu)) (by positivity)
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : (1+z)/(1-z) = (u:ℝ)/v := by
    apply (div_eq_div_iff (sub_pos.mpr hz').ne' hv'.ne').mpr
    dsimp [z]
    field_simp
    ring
  have hs := Real.sum_range_le_log_div hz hz' 12
  rw [he] at hs
  apply le_trans (trunc_lower 12 hv hu)
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
  exact le_of_eq (by ring)

theorem log_cert {u v r : ℕ} (hv : 0<v) (hu : v ≤ u) (hc : cert u v r) :
    (r:ℝ)/scale ≤ Real.logb 2 ((u:ℝ)/v) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have h : (6931471808:ℝ)*r ≤ 10000000000*(trunc u v 12:ℝ) := by exact_mod_cast (show
    6931471808*r ≤ 10000000000*trunc u v 12 from hc)
  have hr := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
  rw [Real.logb, div_le_div_iff₀ hs (Real.log_pos (by norm_num))]
  linarith only [trunc_log hv hu,hr,h]

private lemma log_dyadic (e : ℕ) : bit (2^e) = e := by
  have ht : bit 2 = 1 := by
    rw [bit, Nat.cast_ofNat, Real.logb]; exact div_self (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne'
  rw [bit_pow,ht,mul_one]

theorem lower_bit {u e r : ℕ} (h : 2^e ≤ u) (hc : cert u (2^e) r) :
    (e:ℝ) + (r:ℝ)/scale ≤ bit u := by
  have ht : 0 < (2:ℕ)^e := by positivity
  have hu := ht.trans_le h
  have hl := log_cert ht h hc
  rw [Real.logb_div (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr ht).ne'] at hl
  change _ ≤ bit u - bit (2^e) at hl
  rw [log_dyadic] at hl
  linarith

theorem upper_bit {u e r : ℕ} (hu : 0<u) (h : u ≤ 2^e) (hc : cert (2^e) u r) :
    bit u ≤ (e:ℝ) - (r:ℝ)/scale := by
  have hl := log_cert hu h hc
  rw [Real.logb_div (by positivity) (Nat.cast_pos.mpr hu).ne'] at hl
  change _ ≤ bit (2^e) - bit u at hl
  rw [log_dyadic] at hl
  linarith

theorem lower_frac {u v e r : ℕ} (hv : 0<v) (h : v ≤ u*2^e) (hc : cert (u*2^e) v r) :
    (r:ℝ)/scale - e ≤ Real.logb 2 ((u:ℝ)/v) := by
  have hp : 0 < u := Nat.pos_of_mul_pos_right (hv.trans_le h)
  have hl := log_cert hv h hc
  rw [Nat.cast_mul, mul_div_right_comm, Real.logb_mul (by positivity) (by positivity)] at hl
  change _ ≤ Real.logb 2 ((u:ℝ)/v) + bit (2^e) at hl
  rw [log_dyadic] at hl
  linarith
end AdderBounds.Graph.Config
