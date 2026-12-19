module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Integer bounds for natural logarithms with an explicit tail -/

noncomputable section
open Real Finset
namespace AdderBounds.Precise
def scale : ℕ := 100000000000000000000
def floorSum (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => floorSum u v i + (2 * scale * (u-v)^(2*i+1)) / ((u+v)^(2*i+1) * (2*i+1))

private theorem quotient (x y : ℕ) (hy : 0 < y) :
    ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y ∧ (x:ℝ)/y ≤ ((x/y:ℕ):ℝ)+1 := by
  have h₁ := Nat.div_mul_le_self x y
  have h₂ : x ≤ (x/y+1)*y := by
    have h := Nat.mod_lt x hy
    have he := Nat.mod_add_div x y
    rw [add_mul,one_mul,mul_comm]
    omega
  rw [le_div_iff₀ (Nat.cast_pos.mpr hy),div_le_iff₀ (Nat.cast_pos.mpr hy)]
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

private theorem floor_interval {u v : ℕ} (hv : 0 < v) (hu : v ≤ u) (n : ℕ) :
    let z := ((u:ℝ)-v)/(u+v)
    let T := 2 * scale * ∑ i ∈ range n, z^(2*i+1)/(2*i+1)
    (floorSum u v n:ℝ) ≤ T ∧ T ≤ (floorSum u v n:ℝ)+n := by
  intro z
  dsimp only
  induction n with
  | zero => simp [floorSum]
  | succ i ih =>
    rw [sum_range_succ,mul_add,floorSum,Nat.cast_add,Nat.cast_succ]
    have h := quotient (2*scale*(u-v)^(2*i+1)) ((u+v)^(2*i+1)*(2*i+1)) (by positivity)
    have e : 2 * scale * (z^(2*i+1)/(2*i+1)) =
        ((2*scale*(u-v)^(2*i+1):ℕ):ℝ)/(((u+v)^(2*i+1)*(2*i+1):ℕ):ℝ) := by
      simp only [z,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        Nat.cast_sub hu,div_pow,div_div,mul_div_assoc]
    rw [e]
    exact ⟨add_le_add ih.1 h.1,by linarith only [ih.2,h.2]⟩

private theorem tail {z : ℝ} (hz : 0 ≤ z) (h₁ : z ≤ 1/3) :
    2*scale * (z^43 / (1-z^2)) ≤ 1 := by
  have hp := pow_le_pow_left₀ hz h₁ 43
  have hq := pow_le_pow_left₀ hz h₁ 2
  rw [←mul_div_assoc,div_le_iff₀ (by linarith only [hq] : 0 < 1-z^2)]
  norm_num [scale]
  linarith only [hp,hq]

theorem series {u v b : ℕ} (hv : 0 < v) (hu : v ≤ u) (hd : u ≤ 2*v)
    (hb : floorSum u v 21 = b) :
    (b:ℝ)/scale ≤ log ((u:ℝ)/v) ∧ log ((u:ℝ)/v) ≤ ((b:ℝ)+22)/scale := by
  let z := ((u:ℝ)-v)/(u+v)
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hv' : (0:ℝ)<v := Nat.cast_pos.mpr hv
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hu)) (by positivity)
  have h₁ : z ≤ 1/3 := by
    have h' : (u:ℝ) ≤ 2*v := by exact_mod_cast hd
    exact (div_le_iff₀ (by positivity : (0:ℝ)<u+v)).mpr (by linarith only [h'])
  have hz' : z < 1 := by linarith only [h₁]
  have he : (1+z)/(1-z) = (u:ℝ)/v := by
    apply (div_eq_div_iff (sub_pos.mpr hz').ne' hv'.ne').mpr
    dsimp [z]
    field_simp
    ring
  have lo := mul_le_mul_of_nonneg_left (sum_range_le_log_div hz hz' 21)
    (by positivity : (0:ℝ) ≤ 2*scale)
  have hi := mul_le_mul_of_nonneg_left (log_div_le_sum_range_add hz hz' 21)
    (by positivity : (0:ℝ) ≤ 2*scale)
  rw [he] at lo hi
  have hf := floor_interval hv hu 21
  dsimp only at hf
  rw [hb] at hf
  change (b:ℝ) ≤ 2*scale*(∑ i ∈ range 21,z^(2*i+1)/(2*i+1)) ∧
    2*scale*(∑ i ∈ range 21,z^(2*i+1)/(2*i+1)) ≤ b + ((21:ℕ):ℝ) at hf
  norm_num only [Nat.cast_ofNat] at hf
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hi
  rw [div_le_iff₀ hs,le_div_iff₀ hs]
  constructor
  · linarith only [hf.1,lo]
  · linarith only [hf.2,hi,tail hz h₁]

end AdderBounds.Precise
