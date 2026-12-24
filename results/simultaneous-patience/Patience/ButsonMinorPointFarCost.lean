module
public import Patience.ButsonMinorPointFarScalar

/-! # Harper §3 finite far-cost transfer at the actual source scales

Resolves the remaining far-distance scalar factors for the true
AP shells, including the literal completed interval height and the
p^{-1} factor. The arithmetic pair-count bounds remain explicit. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The genuine completed interval width has no extra loss when the
source shell has U≥p. -/
theorem minorHarperCompletionLength_le_two_mul_div {U T : ℝ} {p : ℕ}
    (hp : 0<p) (hpU : (p:ℝ)≤U) :
    (minorHarperCompletionLength U T p:ℝ)≤2*U/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have hUd : 1≤U/(p:ℝ) := (le_div_iff₀ hp0).2 (by simpa using hpU)
  refine (minorHarperCompletionLength_le (hp0.le.trans hpU) hp).trans ?_
  rw [mul_div_assoc]
  linarith

/-- On the far branch, the actual zero-residue dyadic price is
O(U/p) times its actual first-scale bound. The nonzero residue
part remains its previously checked harmonic estimate. -/
theorem minorHarperFarPairCost_le_of_counts (X j : ℕ) {y δ : ℝ} {a q p : ℕ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (hpy : (p:ℝ)≤y)
    (hX : 0<X) (hf : 1≤|δ*(X:ℝ)|) {α b A M : ℝ}
    (hab : α≤b) (hb : b<1) (hM : 0≤M) :
    let L := 2*(1+|δ*(X:ℝ)|)
    let U := (2:ℝ)^j*(q:ℝ)*L*y
    let V := (X:ℝ)/(U*L)
    let Jc := ⌊log L/log 2⌋₊+1
    let S := minorShellRight X y U p
    let Y := ⌊(X:ℝ)/U⌋₊
    let r := minorPhaseDen q p
    letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
    (minorAPResidueEnvelope S Y r y:ℝ)≤A →
    (minorAPCloseEnvelope S Y r y V:ℝ)≤M →
    (∀ k ∈ range Jc, (minorAPCloseEnvelope S Y r y ((2:ℝ)^(k+1)*V):ℝ) ≤
      M*((2:ℝ)^(k+1))^α) →
    minorHarperFarPairCost X j y δ a q p hq hp ha ≤
      A*(4*(r:ℝ)*(1+log (r:ℝ))) +
        (2+8/(1-(2:ℝ)^(b-1)))*(U/(p:ℝ))*M := by
  classical
  dsimp only
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let V := (X:ℝ)/(U*L)
  let Jc := ⌊log L/log 2⌋₊+1
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  intro hoff hzero hclose
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hy0 := hp0.trans_le hpy
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hL1 : 1≤L := by dsimp [L]; linarith [abs_nonneg (δ*(X:ℝ))]
  have hL0 := zero_lt_one.trans_le hL1
  have hU : 0<U := by dsimp [U]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hδ : δ≠0 := by
    intro he
    norm_num [he] at hf
  have hd : 0 < |(p:ℝ)*δ| := abs_pos.2 (mul_ne_zero hp0.ne' hδ)
  have hguard : (p:ℝ)≤U := hpy.trans (by
    dsimp [U]
    apply le_mul_of_one_le_left hy0.le
    have h₂ : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    calc
      _ ≤ L := hL1
      _ ≤ ((2:ℝ)^j*(q:ℝ))*L := by
        apply le_mul_of_one_le_left hL0.le
        nlinarith only [h₂,hq1,mul_le_mul_of_nonneg_right h₂ hq0.le])
  have hr1 : (1:ℝ)≤r := by exact_mod_cast (minorPhase_reduce hq hp ha 0).1
  let K := 1-(2:ℝ)^(b-1)
  have hK : 0<K := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hb))
  have ht := minorHarper_far_close_tail_le hV hd hM hab hb
    (fun t => (minorAPCloseEnvelope S Y r y t:ℝ)) hclose
  have hw := minorHarper_far_width_le hX0 hU hp.pos hf
  change 1/(V*|(p:ℝ)*δ|)≤4*U/(p:ℝ) at hw
  have ht' : (2/(K*V*|(p:ℝ)*δ|))*M ≤ (8/K)*(U/(p:ℝ))*M := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (show 0≤2/K by positivity)) hM
    have he : (2/(K*V*|(p:ℝ)*δ|))*M = (2/K)*(1/(V*|(p:ℝ)*δ|))*M := by field_simp
    rw [he]
    exact h.trans_eq (by ring)
  have hwidth := minorHarperCompletionLength_le_two_mul_div (T:=T) hp.pos hguard
  have hnear : (minorHarperCompletionLength U T p:ℝ)*(minorAPCloseEnvelope S Y r y V:ℝ) ≤
       (2*U/(p:ℝ))*M :=
    mul_le_mul hwidth hzero (by positivity) (by positivity)
  change (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
    ((minorHarperCompletionLength U T p:ℝ)*(minorAPCloseEnvelope S Y r y V:ℝ) +
      ∑ k ∈ range Jc, (minorAPCloseEnvelope S Y r y ((2:ℝ)^(k+1)*V):ℝ)/
        ((2:ℝ)^k*V*|(p:ℝ)*δ|)) ≤ _
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hoff (by
      have hlog := log_nonneg hr1
      positivity)
  · exact (add_le_add hnear (ht.trans ht')).trans_eq (by dsimp [K]; ring)

/-- Near-side scalar accounting: the actual zero-residue prefix
cost retains the same 2U/p completed width. -/
theorem minorHarperNearPairCost_le_of_counts (X j : ℕ) {y δ : ℝ} {a q p : ℕ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (hpy : (p:ℝ)≤y)
    {A M : ℝ} :
    let L := 2*(1+|δ*(X:ℝ)|)
    let U := (2:ℝ)^j*(q:ℝ)*L*y
    let S := minorShellRight X y U p
    let Y := ⌊(X:ℝ)/U⌋₊
    let r := minorPhaseDen q p
    letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
    (minorAPResidueEnvelope S Y r y:ℝ)≤A →
    (∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ))≤M →
    minorHarperNearPairCost X j y δ a q p hq hp ha ≤
      A*(4*(r:ℝ)*(1+log (r:ℝ)))+(2*U/(p:ℝ))*M := by
  classical
  dsimp only
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  intro hoff hzero
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hy0 := hp0.trans_le hpy
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hL1 : 1≤L := by dsimp [L]; linarith [abs_nonneg (δ*(X:ℝ))]
  have hL0 := zero_lt_one.trans_le hL1
  have hU : 0<U := by dsimp [U]; positivity
  have hguard : (p:ℝ)≤U := hpy.trans (by
    dsimp [U]
    apply le_mul_of_one_le_left hy0.le
    have h₂ : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    calc
      _ ≤ L := hL1
      _ ≤ ((2:ℝ)^j*(q:ℝ))*L := by
        apply le_mul_of_one_le_left hL0.le
        nlinarith only [h₂,hq1,mul_le_mul_of_nonneg_right h₂ hq0.le])
  have hr1 : (1:ℝ)≤r := by exact_mod_cast (minorPhase_reduce hq hp ha 0).1
  change (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
    (minorHarperCompletionLength U T p:ℝ) *
      (∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ)) ≤ _
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hoff (by
      have hlog := log_nonneg hr1
      positivity)
  · exact mul_le_mul (minorHarperCompletionLength_le_two_mul_div (T:=T) hp.pos hguard)
      hzero (by positivity) (by positivity)

end
end Patience.Sharp
