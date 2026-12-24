module
public import Patience.PrimitiveSupportUnion
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The simultaneous support failure vanishes for u ≥ 1024 log h/h -/

namespace Patience.Primitive
open FiniteLaw Matrix

private theorem choose_exp (n k : ℕ) (v : ℝ) (hv : 0 < v) :
    (n.choose k:ℝ) ≤ Real.exp (v*n-k*Real.log v) := by
  by_cases h : k ≤ n
  · have H : v^k*(n.choose k:ℝ) ≤ (v+1)^n := by
      rw [add_pow]; simp only [one_pow,mul_one]
      exact Finset.single_le_sum (f:=fun j => v^j*(n.choose j:ℝ)) (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : k<n+1))
    rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log hv,le_div_iff₀ (pow_pos hv _),Real.exp_mul_natCast]
    calc
      _ = v^k*(n.choose k:ℝ) := by ring
      _ ≤ _ := H
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<k),(Real.exp_pos _).le]

/-- Fixed-tilt entropy estimate. It is enough for a very small but absolute
density of rows and does not require an asymptotic Stirling error. -/
private theorem thin_choose {h n k : ℕ} (hn : n ≤ h) (hk : 65536*k ≤ h) :
    (n.choose k:ℝ) ≤ Real.exp ((h:ℝ)/128) := by
  refine (choose_exp n k (1/256) (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
  have hlog : Real.log (1/256) = -8*Real.log 2 := by
    rw [one_div,Real.log_inv,show (256:ℝ)=(2:ℝ)^8 by norm_num,Real.log_pow]; norm_num
  rw [hlog]
  have h' : (n:ℝ) ≤ h := by exact_mod_cast hn
  have hk' : 65536*(k:ℝ) ≤ h := by exact_mod_cast hk
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ 1-Real.log 2 by linarith)]

private theorem choose_coarse {h n k t : ℕ} (hh : 1 ≤ h) (hn : n ≤ h) (ht : t ≤ k) :
    (n.choose t:ℝ) ≤ Real.exp ((k:ℝ)*Real.log h) := by
  have hnat : n.choose t ≤ h^k := (Nat.choose_le_pow n t).trans
    ((Nat.pow_le_pow_left hn t).trans (Nat.pow_le_pow_right hh ht))
  rw [Real.exp_natCast_mul,Real.exp_log (by exact_mod_cast (by omega : 0<h))]
  exact_mod_cast hnat

/-- Each summand without the polynomial witness-count prefactor. Small supports
use the u-dependent rate; once ku exceeds one, use the fixed tilt. -/
public theorem support_summand_decay {h n t : ℕ} (hh : 42 ≤ h) (hn : n ≤ h)
    (hgap : h ≤ 4*(n-(t+1))) (ht : 65536*(t+1) ≤ h)
    (u : ℝ) (hu : 0 ≤ u) (hbudget : 1024*Real.log h ≤ u*h) :
    (h.choose (t+1):ℝ)*(n.choose t:ℝ)*Real.exp (-min (((t+1:ℕ):ℝ)*u) 1/8)^(n-(t+1)) ≤
      (h:ℝ)⁻¹^8 + Real.exp (-(h:ℝ)/64) := by
  let k := t+1
  let m := n-k
  have hp : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hl := Real.log_nonneg (show 1 ≤ (h:ℝ) by exact_mod_cast (by omega : 1≤h))
  have hkm : (h:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hgap
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1≤t+1)
  have hku : (k:ℝ)*u ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hu
  change _*_*Real.exp (-min ((k:ℝ)*u) 1/8)^m ≤ _
  rw [← Real.exp_natCast_mul]
  by_cases hsmall : (k:ℝ)*u ≤ 1
  · rw [min_eq_left hsmall]
    have a := choose_coarse (h:=h) (k:=k) (by omega) le_rfl le_rfl
    have b := choose_coarse (h:=h) (k:=k) (by omega) hn (by dsimp [k]; omega : t≤k)
    have hmu : 256*Real.log h ≤ (m:ℝ)*u := by nlinarith [mul_le_mul_of_nonneg_right hkm hu]
    have H : (k:ℝ)*Real.log h+(k:ℝ)*Real.log h+(m:ℝ)*(-(k*u)/8) ≤ -(8*Real.log h) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hmu), mul_nonneg (sub_nonneg.mpr hk1) hl]
    calc
      _ ≤ Real.exp (k*Real.log h)*Real.exp (k*Real.log h)*Real.exp (m*(-(k*u)/8)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul a b (Nat.cast_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]
      _ ≤ Real.exp (-(8*Real.log h)) := Real.exp_le_exp.mpr H
      _ = (h:ℝ)⁻¹^8 := by rw [Real.exp_neg,show (8:ℝ)*Real.log h=(8:ℕ)*Real.log h by norm_num,
        Real.exp_natCast_mul,Real.exp_log hp,inv_pow]
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [min_eq_right (by linarith)]
    have a := thin_choose (n:=h) le_rfl ht
    have b := thin_choose (k:=t) hn (by omega)
    have H : (h:ℝ)/128+(h:ℝ)/128+(m:ℝ)*(-1/8) ≤ -(h:ℝ)/64 := by linarith
    calc
      _ ≤ Real.exp ((h:ℝ)/128)*Real.exp ((h:ℝ)/128)*Real.exp (m*(-1/8)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul a b (Nat.cast_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]
      _ ≤ Real.exp (-(h:ℝ)/64) := Real.exp_le_exp.mpr H
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Explicit failure budget, uniform in every sign/base matrix, modulus, and normal. -/
@[expose] public noncomputable def supportFailure (h : ℕ) : ℝ :=
  2*(h:ℝ)⁻¹^3+2*(h:ℝ)^5*Real.exp (-(h:ℝ)/64)

/-- On the whole sparse-phase law of n independent columns, a single event excludes
all small normals in every prime field simultaneously. The right-hand side tends to zero. -/
public theorem simultaneous_support_decay {h n g : ℕ} (hh : 42 ≤ h) (hn : 0 < n) (hnh : n ≤ h)
    (hg : 65536*g ≤ h) (hgap : h ≤ 4*(n-g))
    (base sign : Fin n → Fin h → ℤ) (hsgn : ∀ j i, sign j i = 1 ∨ sign j i = -1)
    (hb : ∀ j i (b : Bool), |((base j i + if b then sign j i else 0 : ℤ):ℝ)| ≤ Real.exp (20*(h:ℝ)))
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) (hbudget : 1024*Real.log h ≤ u*h) :
    (independent (fun _ : Fin n => bits (Fin h) u hu.le (by linarith))).prob
      (fun x => ∃ (p : ℕ) (_ : p.Prime) (v : Fin h → ZMod p), v ≠ 0 ∧
        v ᵥ* (sparseMatrix base sign x).map (Int.castRingHom (ZMod p)) = 0 ∧
        (rowSupport v).card ≤ g) ≤ supportFailure h := by
  refine (simultaneous_support_union hh hn (by omega) base sign hsgn hb u hu hu').trans ?_
  let R := (h:ℝ)⁻¹^8+Real.exp (-(h:ℝ)/64)
  have hp : (0:ℝ) < h := by exact_mod_cast (by omega : 0<h)
  have hH : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1≤h)
  have hnr : (n:ℝ) ≤ h := by exact_mod_cast hnh
  have hgr : (g:ℝ) ≤ h := by exact_mod_cast (by omega : g≤h)
  have hcoef : (n:ℝ)*(h^3+1:ℕ) ≤ 2*(h:ℝ)^4 := by
    have hh3 := one_le_pow₀ hH (n:=3)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (show 0 ≤ (h:ℝ)^3+1 by positivity),
      mul_nonneg hp.le (sub_nonneg.mpr hh3)]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∑ _t : Fin g, (2*(h:ℝ)^4)*R := by
      apply Finset.sum_le_sum; intro t _
      have ha := support_summand_decay (t:=t.val) hh hnh (by omega) (by omega) u hu.le hbudget
      calc
        _ = ((n:ℝ)*(h^3+1:ℕ))*((h.choose (t.val+1):ℝ)*(n.choose t.val:ℝ)*
          Real.exp (-min (((t.val+1:ℕ):ℝ)*u) 1/8)^(n-(t.val+1))) := by ring
        _ ≤ _ := mul_le_mul hcoef ha (by positivity) (by positivity)
    _ = (g:ℝ)*(2*(h:ℝ)^4)*R := by simp [mul_assoc]
    _ ≤ (h:ℝ)*(2*(h:ℝ)^4)*R := by gcongr
    _ = supportFailure h := by dsimp [R,supportFailure]; field_simp

open Filter Topology in
/-- The explicit failure budget really is o(1). -/
public theorem supportFailure_tendsto : Tendsto supportFailure atTop (𝓝 0) := by
  have h0 : Tendsto (fun h : ℕ => ((h:ℝ)⁻¹)^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 3
  have h1 : Tendsto (fun h : ℕ => (h:ℝ)/64) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp h1
  have H := (h0.const_mul (2:ℝ)).add (h2.const_mul (2*64^5:ℝ))
  simp only [mul_zero,add_zero] at H
  refine H.congr fun h => ?_
  dsimp [supportFailure]; rw [neg_div]; ring

end Patience.Primitive
