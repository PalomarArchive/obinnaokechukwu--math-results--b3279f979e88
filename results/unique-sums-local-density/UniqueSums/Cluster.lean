module

public import UniqueSums.CantorCount
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Positioning an odd-dilate cluster inside a relative interval (Lemma 2.2). -/

namespace UniqueSums

/-- Geometric scale and an odd multiple in the middle quarter, with uniformly bounded index. -/
theorem cluster_scale {c x : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hx : 1 ≤ c*x/8) :
    ∃ (q j : ℕ),
      c*x/32 < (4:ℝ)^q ∧ (4:ℝ)^q ≤ c*x/8 ∧
      x+c*x/4 < (2*(j:ℝ)+1)*4^q ∧
      (2*(j:ℝ)+1)*4^q ≤ x+c*x/2 ∧ (j:ℝ) ≤ 24/c := by
  obtain ⟨q,hq,hq'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 4)
  let w := (4:ℝ)^q
  have hw : 0 < w := by positivity
  have hw' : c*x/32 < w := by
    rw [pow_succ] at hq'; dsimp [w]; linarith
  have hx' : 0 < x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  let a := (x+c*x/4)/w
  let j := ⌊(a+1)/2⌋₊
  have ha : 0 ≤ (a+1)/2 := by dsimp [a]; positivity
  have hj := Nat.floor_le ha
  have hj' := Nat.lt_floor_add_one ((a+1)/2)
  change (j:ℝ) ≤ _ at hj
  change _ < (j:ℝ)+1 at hj'
  have ha' : a*w = x+c*x/4 := div_mul_cancel₀ _ hw.ne'
  have h1 : a < 2*(j:ℝ)+1 := by linarith
  have h2 : 2*(j:ℝ)+1 ≤ a+2 := by linarith
  have hm1 := mul_lt_mul_of_pos_right h1 hw
  have hm2 := mul_le_mul_of_nonneg_right h2 hw.le
  rw [ha'] at hm1
  rw [add_mul a 2 w,ha'] at hm2
  have hu : (2*(j:ℝ)+1)*w ≤ x+c*x/2 := by
    change w ≤ _ at hq
    linarith
  refine ⟨q,j,hw',hq,hm1,hu,?_⟩
  apply (le_div_iff₀ hc).2
  have jt : 0 < 2*(j:ℝ)+1 := by positivity
  have hb := mul_lt_mul_of_pos_left hw' jt
  have hcxx := mul_le_mul_of_nonneg_right hc' hx'.le
  by_contra! hn
  have hh := mul_lt_mul_of_pos_right hn hx'
  nlinarith

/-- Each selected element really belongs to the *same explicit set* and target interval.
The cluster size parameter is uniformly proportional to x before choosing the lower digits. -/
theorem exact_cluster_placement {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ X : ℝ, ∀ x ≥ X, ∃ (j p : ℕ), j ≤ ⌈24/c⌉₊ ∧
      c*x/(32*(4:ℝ)^(⌈24/c⌉₊+1)) < (4:ℝ)^p ∧
      ∀ u ∈ CantorFour, (u:ℝ) ≤ c*4^p/8 →
        piece j (4^p+u) ∈ explicitA ∧
          x < (piece j (4^p+u):ℝ) ∧ (piece j (4^p+u):ℝ) ≤ (1+c)*x := by
  let J := ⌈24/c⌉₊
  let W := (4:ℝ)^(J+1)
  have hw : 1 ≤ W := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  have hw' : 0 < W := by linarith
  refine ⟨32*W/c, ?_⟩
  intro x hx
  have hx1 := (div_le_iff₀ hc).mp hx
  have hx2 : 1 ≤ c*x/8 := by nlinarith
  obtain ⟨q,j,hq,hq',hl,hu,hj⟩ := cluster_scale hc hc' hx2
  have hjJ : j ≤ J := by
    have := Nat.le_ceil (24/c)
    exact_mod_cast hj.trans this
  have hJq : J+1 ≤ q := by
    by_contra! h
    have hpow : (4:ℝ)^q ≤ W := pow_le_pow_right₀ (by norm_num) h.le
    nlinarith
  let p := q-(j+1)
  have hpp : q = (j+1)+p := by dsimp [p]; omega
  have heq : (4:ℝ)^q = 4^(j+1)*4^p := by conv_lhs => rw [hpp,pow_add]
  have hwj : (4:ℝ)^(j+1) ≤ W := pow_le_pow_right₀ (by norm_num) (by omega)
  have hjw : (4:ℝ)^j ≤ W := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp0 : 0 < (4:ℝ)^p := by positivity
  refine ⟨j,p,hjJ,?_,?_⟩
  · change c*x/(32*W) < (4:ℝ)^p
    rw [div_lt_iff₀ (by positivity : 0 < 32*W)]
    have hh := mul_le_mul_of_nonneg_right hwj hp0.le
    rw [← heq] at hh
    linarith
  · intro u huC hub
    have huH : u < 4^p := by
      have hcH := mul_le_mul_of_nonneg_right hc' hp0.le
      have hh : (u:ℝ) < 4^p := by linarith
      exact_mod_cast hh
    refine ⟨⟨j,4^p+u, high_bit_insert huC huH,rfl⟩,?_⟩
    have hf : (piece j (4^p+u):ℝ) =
        (2*(j:ℝ)+1)*4^q + 4^j + (4^(j+1)*(2*(j:ℝ)+1))*(u:ℝ) := by
      simp only [piece,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
      rw [heq,pow_succ]; ring
    rw [hf]
    have hpos : 0 < (4:ℝ)^j := by positivity
    have hxpos : 0 < x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
    have hcx := mul_pos hc hxpos
    have hww : 0 ≤ (4:ℝ)^(j+1)*(2*(j:ℝ)+1) := by positivity
    have hb := mul_le_mul_of_nonneg_left hub hww
    have hbo : (4:ℝ)^(j+1)*(2*(j:ℝ)+1)*(c*4^p/8) = c/8*((2*(j:ℝ)+1)*4^q) := by
      rw [heq]; ring
    rw [hbo] at hb
    have hh := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/8)
    have hcc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hxpos.le)
      (by positivity : 0 ≤ c)
    constructor
    · nlinarith [mul_nonneg hww (Nat.cast_nonneg (α := ℝ) u)]
    · nlinarith

/-- The uniform proportional-size formulation used in the local-density proof. -/
theorem cluster_placement {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ lam > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
    ∃ (j p : ℕ), lam*x ≤ (4:ℝ)^p ∧
      ∀ u ∈ CantorFour, (u:ℝ) ≤ c*4^p/8 →
        piece j (4^p+u) ∈ explicitA ∧
          x < (piece j (4^p+u):ℝ) ∧ (piece j (4^p+u):ℝ) ≤ (1+c)*x := by
  obtain ⟨X,H⟩ := exact_cluster_placement hc hc'
  refine ⟨c/(32*(4:ℝ)^(⌈24/c⌉₊+1)),by positivity,X,?_⟩
  intro x hx
  obtain ⟨j,p,_,h1,h2⟩ := H x hx
  exact ⟨j,p,by rw [div_mul_eq_mul_div]; exact h1.le,h2⟩

end UniqueSums
