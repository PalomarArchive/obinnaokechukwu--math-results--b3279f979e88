module
public import Patience.ButsonAnalyticCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Ring.GeomSum

/-! # Geometric sums and perturbed rational phases in Harper §3

The exact complete interval geometric-sum cap uses the norm on the
unit additive circle, the distance to the nearest integer. Rational
phases separate the nonzero residue classes by at least 1/q. The
source perturbation of size at most 1/(2q) therefore preserves the
nonzero phase scale and leaves the zero class exactly unwrapped. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem circleChar_mul (x y : ℝ) :
    smoothCircleChar (x+y) = smoothCircleChar x * smoothCircleChar y := by
  simp only [smoothCircleChar,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem circleChar_int (n : ℤ) : smoothCircleChar n = 1 := by
  unfold smoothCircleChar
  rw [Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I n

private theorem circleChar_norm (x : ℝ) : ‖smoothCircleChar x‖=1 := by
  simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]

private theorem circleChar_nat_mul (x : ℝ) (n : ℕ) :
    smoothCircleChar ((n:ℝ)*x) = (smoothCircleChar x)^n := by
  induction n with
  | zero => simp [smoothCircleChar]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,circleChar_mul,ih,pow_succ]

/-- Chord lower bound for the actual additive character, valid even at
integer phases. It turns the geometric denominator into torus distance. -/
theorem smoothCircleChar_sub_one_ge (x : ℝ) :
    4*‖(x : UnitAddCircle)‖ ≤ ‖smoothCircleChar x-1‖ := by
  let u := x - (round x : ℤ)
  have hu : |u|≤1/2 := abs_sub_round x
  have he : smoothCircleChar x = smoothCircleChar u := by
    rw [show x=u+((round x:ℤ):ℝ) by dsimp [u]; ring,circleChar_mul,circleChar_int,mul_one]
  rw [he,UnitAddCircle.norm_eq]
  change 4*|u| ≤ ‖smoothCircleChar u-1‖
  have hc : smoothCircleChar u = Complex.exp (Complex.I*((2*π*u : ℝ):ℂ)) := by
    simp only [smoothCircleChar,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 1
    ring
  rw [hc,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hπ : |π*u| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hb := mul_abs_le_abs_sin hπ
  rw [show ((2*π*u:ℝ)/2)=π*u by ring,abs_mul,abs_of_pos pi_pos] at *
  have hm : 2/π * (π*|u|) = 2*|u| := by field_simp [pi_ne_zero]
  rw [hm] at hb
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- The number of terms is always a bound, including integer phases. -/
theorem smoothCircleChar_interval_norm_le (A n : ℕ) (x : ℝ) :
    ‖∑ i ∈ Finset.range n, smoothCircleChar (((A+i:ℕ):ℝ)*x)‖ ≤ (n:ℝ) :=
  (norm_sum_le _ _).trans (by simp [circleChar_norm])

/-- Harper's geometric progression factor on a block of n consecutive
integers, bounded by min(n,1/torus distance) away from integer phases. -/
theorem smoothCircleChar_interval_norm_le_min (A n : ℕ) (x : ℝ)
    (hx : 0 < ‖(x : UnitAddCircle)‖) :
    ‖∑ i ∈ Finset.range n, smoothCircleChar (((A+i:ℕ):ℝ)*x)‖ ≤
      min (n:ℝ) (1/‖(x : UnitAddCircle)‖) := by
  refine le_min (smoothCircleChar_interval_norm_le A n x) ?_
  let z := smoothCircleChar x
  have hz : ‖z‖=1 := circleChar_norm x
  have hpos : 0 < ‖z-1‖ := (mul_pos (by norm_num : (0:ℝ)<4) hx).trans_le
    (smoothCircleChar_sub_one_ge x)
  simp only [Nat.cast_add,add_mul,circleChar_mul,circleChar_nat_mul,← Finset.mul_sum]
  change ‖z^A * ∑ i ∈ range n,z^i‖ ≤ _
  rw [norm_mul,norm_pow,hz,one_pow,one_mul]
  have hgeom := congrArg norm (geom_sum_mul z n)
  rw [norm_mul] at hgeom
  have hn : ‖z^n-1‖≤2 := by
    have h := norm_sub_le (z^n) (1:ℂ)
    norm_num [norm_pow,hz] at h
    exact h
  apply (le_div_iff₀ hx).2
  have hc : ‖(x:UnitAddCircle)‖ ≤ ‖z-1‖ := by
    linarith only [smoothCircleChar_sub_one_ge x,hx]
  have hmul := mul_le_mul_of_nonneg_left (smoothCircleChar_sub_one_ge x)
    (norm_nonneg (∑ i ∈ range n,z^i))
  rw [hgeom] at hmul
  nlinarith only [hmul,hn]

/-- Uniform geometric bound with the integer-phase convention used in
the source: at distance zero the minimum is the interval length. -/
theorem smoothCircleChar_Ico_norm_le (A B : ℕ) (x : ℝ) :
    ‖∑ i ∈ Finset.Ico A B, smoothCircleChar ((i:ℝ)*x)‖ ≤
      if ‖(x:UnitAddCircle)‖=0 then ((B-A:ℕ):ℝ) else
        min ((B-A:ℕ):ℝ) (1/‖(x:UnitAddCircle)‖) := by
  rw [Finset.sum_Ico_eq_sum_range]
  by_cases hx : ‖(x:UnitAddCircle)‖=0
  · exact (ite_eq_left hx).symm ▸ smoothCircleChar_interval_norm_le A (B-A) x
  · rw [ite_eq_right hx]
    exact smoothCircleChar_interval_norm_le_min A (B-A) x (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

/-- A nonzero rational residue represented by z/q is at distance at
least 1/q from every integer. The numerator may be a signed difference. -/
theorem minorRationalPhase_norm_lower {z : ℤ} {q : ℕ} (hq : 0<q)
    (hz : ¬ (q:ℤ)∣z) :
    1/(q:ℝ) ≤ ‖(((z:ℝ)/(q:ℝ) : ℝ) : UnitAddCircle)‖ := by
  let x : ℝ := (z:ℝ)/(q:ℝ)
  let k : ℤ := round x
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hne : z-k*(q:ℤ) ≠ 0 := by
    intro h
    exact hz ⟨k,by rw [mul_comm]; omega⟩
  have hint : (1:ℝ) ≤ |((z-k*(q:ℤ):ℤ):ℝ)| := by
    have hpos := abs_pos.mpr hne
    exact_mod_cast (show (1:ℤ)≤|z-k*(q:ℤ)| by omega)
  rw [UnitAddCircle.norm_eq]
  change 1/(q:ℝ) ≤ |x-(k:ℝ)|
  have hx : x-(k:ℝ) = ((z-k*(q:ℤ):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    dsimp [x]
    field_simp [hq0.ne']
  rw [hx,abs_div,abs_of_pos hq0]
  exact div_le_div_of_nonneg_right hint hq0.le

/-- The two modulo-q branches in Harper §3, for any rational numerator
including (n₁−n₂)pa and its reduced form if p divides q. -/
theorem minorRationalPhase_perturb {z : ℤ} {q : ℕ} (hq : 0<q) {δ : ℝ}
    (hδ : |δ| ≤ 1/(2*(q:ℝ))) :
    let R : UnitAddCircle := (((z:ℝ)/(q:ℝ):ℝ) : UnitAddCircle)
    let S : UnitAddCircle := ((((z:ℝ)/(q:ℝ))+δ : ℝ) : UnitAddCircle)
    ((q:ℤ)∣z → ‖S‖=|δ|) ∧
      (¬ (q:ℤ)∣z → ‖R‖/2 ≤ ‖S‖ ∧ ‖S‖ ≤ 3*‖R‖/2) := by
  dsimp only
  let R : UnitAddCircle := (((z:ℝ)/(q:ℝ):ℝ) : UnitAddCircle)
  change ((q:ℤ)∣z → ‖((((z:ℝ)/(q:ℝ))+δ : ℝ) : UnitAddCircle)‖=|δ|) ∧ _
  rw [AddCircle.coe_add]
  change ((q:ℤ)∣z → ‖R+(δ:UnitAddCircle)‖=|δ|) ∧
    (¬ (q:ℤ)∣z → ‖R‖/2≤‖R+(δ:UnitAddCircle)‖ ∧ ‖R+(δ:UnitAddCircle)‖≤3*‖R‖/2)
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hs : |δ|≤1/2 := hδ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hδnorm : ‖(δ:UnitAddCircle)‖=|δ| :=
    (AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) one_ne_zero).2 (by simpa using hs)
  constructor
  · rintro ⟨k,hzk⟩
    have hR : R=0 := by
      dsimp [R]
      rw [hzk,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ hq0.ne']
      simp
    rw [hR,zero_add,hδnorm]
  · intro hz
    have hb : 1/(q:ℝ) ≤ ‖R‖ := minorRationalPhase_norm_lower hq hz
    have hh : |δ| ≤ ‖R‖/2 := by
      refine hδ.trans ?_
      rw [show (1:ℝ)/(2*q)=(1/(q:ℝ))/2 by ring]
      exact div_le_div_of_nonneg_right hb (by norm_num)
    have hu := norm_add_le R (δ:UnitAddCircle)
    have hl := norm_sub_le (R+(δ:UnitAddCircle)) (δ:UnitAddCircle)
    rw [add_sub_cancel_right,hδnorm] at hl
    rw [hδnorm] at hu
    exact ⟨by linarith,by linarith⟩

/-- The exact Harper §3 phase-error budget for the actual dyadic right
factors, with L=2(1+|δX|) and smallest prime bound p≤y. -/
theorem minorDyadicPhase_error {X y δ : ℝ} {q p n₁ n₂ j : ℕ}
    (hX : 0≤X) (hy : 0<y) (hq : 0<q) (hp : (p:ℝ)≤y)
    (hn₁ : (n₁:ℝ)≤X/(2^j*(q:ℝ)*(2*(1+|δ*X|))*y))
    (hn₂ : (n₂:ℝ)≤X/(2^j*(q:ℝ)*(2*(1+|δ*X|))*y)) :
    |((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ| ≤ 1/(2*(q:ℝ)) := by
  let L := 2*(1+|δ*X|)
  let D : ℝ := (2:ℝ)^j
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hL : 0<L := by dsimp [L]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hD1 : 1≤D := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hp' : (p:ℝ) ≤ D*y := hp.trans (by nlinarith only [mul_le_mul_of_nonneg_right hD1 hy.le])
  have hsub : |(n₁:ℝ)-(n₂:ℝ)| ≤ X/(D*(q:ℝ)*L*y) := by
    rw [abs_le]
    constructor <;> linarith only [hn₁,hn₂,Nat.cast_nonneg (α:=ℝ) n₁,Nat.cast_nonneg (α:=ℝ) n₂]
  have hU : 0≤X/(D*(q:ℝ)*L*y) := by positivity
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
  calc
    _ ≤ (X/(D*(q:ℝ)*L*y))*(D*y)*|δ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsub hp' (by positivity) hU) (abs_nonneg _)
    _ = |δ*X|/((q:ℝ)*L) := by
      rw [abs_mul,abs_of_nonneg hX]
      field_simp [hD.ne',hq0.ne',hL.ne',hy.ne']
    _ ≤ _ := by
      dsimp [L]
      apply (div_le_div_iff₀ (mul_pos hq0 hL) (by positivity)).2
      nlinarith only [hq0.le]

end
end Patience.Sharp
