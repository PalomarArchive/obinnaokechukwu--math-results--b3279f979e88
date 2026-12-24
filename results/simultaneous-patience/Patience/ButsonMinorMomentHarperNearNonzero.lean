module
public import Patience.ButsonMinorMomentHarperNearPrefix
public import Patience.ButsonMinorMomentHarperResidueWeight

/-! The actual nonzero residues in the small-perturbation region
of Harper Proposition 4. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- In the true near-zone |mη|≤1/(2q), all nonzero residues
contribute only O(Ψ(X,y) log³X K^(-9/10)). -/
theorem harperNear_nonzero_weight_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (q a : ℕ) (K η : ℝ) (S : Finset ℕ),
        0<q → a.Coprime q → 16≤K → K≤(X:ℝ)^((1:ℝ)/100) →
        (q:ℝ)≤K*(log (X:ℝ))^12 → q≤X →
        (∀ m∈S, m∈friables X y ∧ ¬q∣m ∧ (m:ℝ)≤(X:ℝ)/K ∧
          |(m:ℝ)*η|≤1/(2*(q:ℝ))) →
        (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
          C*((friables X y).card:ℝ)*(log (X:ℝ))^3*K^(-(9:ℝ)/10) := by
  classical
  obtain ⟨D,hD,hPrefix⟩ := harperNear_prefix_eventual hκ
  refine ⟨16*D,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have hh : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<2*(κ:ℝ))]
  have hb : 1-1/(κ:ℝ)<b := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : (0:ℝ)<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hPrefix,smoothSaddle_eventually_lower_test hκp (by norm_num) hLow,
    smoothSaddle_eventually_upper_test hκp hb0 hb1 hb,ht.eventually_ge_atTop 1]
    with X hPrefix hα hα1 hlog
  dsimp only
  intro q a K η S hq ha hK hKX hqK hqX hS
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := log (X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let Y := ⌊(X:ℝ)/K⌋₊
  let A := D*Ψ*((q:ℝ)*K)^(-α)*L
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK0 : 0<K := by linarith
  have hK1 : 1≤K := by linarith
  have hL : 0<L := by dsimp [L]; linarith
  have hL1 : 1≤L := hlog
  have hA : 0≤A := by dsimp [A,Ψ]; positivity
  have hzero (m : ℕ) (hm : m∈S) : ¬(q:ℤ)∣(a:ℤ)*(m:ℤ)+0 := by
    rw [add_zero]
    intro hid
    have hd : q∣a*m := by exact_mod_cast hid
    exact (hS m hm).2.1 ((ha.symm.dvd_mul_left).mp hd)
  have hcard (c : ℕ) : ((S.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A := by
    have hsub : (S.filter (fun m => m ≡ c [MOD q]))⊆minorSmoothProgression Y y 0 Y c q := by
      intro m hm
      obtain ⟨hmS,hmMod⟩ := mem_filter.mp hm
      obtain ⟨hmF,_,hmCap,_⟩ := hS m hmS
      obtain ⟨_,hm0,hmP⟩ := mem_friables_iff.mp hmF
      have hh : m≤Y := Nat.le_floor hmCap
      exact mem_filter.mpr ⟨mem_friables_iff.mpr ⟨hh,hm0,hmP⟩,by positivity,
        by simpa only [zero_add] using (show (m:ℝ)≤Y by exact_mod_cast hh),hmMod⟩
    exact (by exact_mod_cast card_le_card hsub : _ ≤ ((minorSmoothProgression Y y 0 Y c q).card:ℝ)).trans
      (hPrefix c q K hq hK hKX hqK)
  let F (m : ℕ) := (q:ℝ)/((min (((a:ℤ)*(m:ℤ)+0):ZMod q).val
    (q-(((a:ℤ)*(m:ℤ)+0):ZMod q).val):ℕ):ℝ)
  have ht (m : ℕ) (hm : m∈S) : momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)) ≤4*F m := by
    have he : |(m:ℝ)*η|≤3/(4*(q:ℝ)) := (hS m hm).2.2.2.trans (by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2*q) (by positivity : (0:ℝ)<4*q)).2
      linarith)
    have hh := harperResidue_kernel_le (X:=X) (m:=m) hq _ (hzero m hm) he
    have heq : (m:ℝ)*((a:ℝ)/q+η)=((((a:ℤ)*(m:ℤ)+0):ℤ):ℝ)/q+(m:ℝ)*η := by push_cast; ring
    rw [←heq] at hh
    exact hh.trans_eq (by simp only [F,Int.cast_mul,Int.cast_natCast,add_zero]; ring)
  have hsum : (∑ m∈S,F m)≤(2*(q:ℝ)*(1+log (q:ℝ)))*A := by
    simpa only [F,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_zero,add_zero] using
      harperResidue_weighted_le hq a ha 0 S hA hzero hcard
  have hLq : 1+log (q:ℝ)≤2*L := by
    have h := log_le_log hq0 (show (q:ℝ)≤X by exact_mod_cast hqX)
    dsimp [L] at *
    linarith
  have hαlo : (19:ℝ)/20≤α := hα
  have hαhi : α≤1 := by dsimp [α,y]; linarith
  have hQ : (q:ℝ)^(1-α)≤K^(1-α)*L := by
    have hpow : (L^12)^(1-α)≤L := by
      rw [←rpow_natCast,←rpow_mul hL.le]
      refine (rpow_le_rpow_of_exponent_le hL1 ?_).trans_eq (rpow_one _)
      norm_num
      linarith
    refine (rpow_le_rpow hq0.le hqK (sub_nonneg.mpr hαhi)).trans ?_
    rw [mul_rpow hK0.le (by positivity)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpowK : K^(1-α)*K^(-α)≤K^(-(9:ℝ)/10) := by
    rw [←rpow_add hK0]
    exact rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have he : (q:ℝ)*((q:ℝ)*K)^(-α)=(q:ℝ)^(1-α)*K^(-α) := by
    rw [mul_rpow hq0.le hK0.le,rpow_sub hq0,rpow_one,rpow_neg hq0.le]
    ring
  refine (sum_le_sum ht).trans ?_
  rw [←mul_sum]
  calc
    _ ≤ 4*((2*(q:ℝ)*(1+log (q:ℝ)))*A) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (8*D*Ψ)*((q:ℝ)^(1-α)*K^(-α))*(1+log (q:ℝ))*L := by dsimp [A]; rw [←he]; ring
    _ ≤ (8*D*Ψ)*((K^(1-α)*L)*K^(-α))*(2*L)*L := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (by positivity))
          (by positivity)) hLq (by
            have h := log_nonneg hq1
            positivity) (by positivity)) hL.le
    _ = (16*D*Ψ)*L^3*(K^(1-α)*K^(-α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpowK (by positivity)

end
end Patience.Sharp
