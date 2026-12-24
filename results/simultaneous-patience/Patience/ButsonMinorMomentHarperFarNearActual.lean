module
public import Patience.ButsonMinorMomentHarperFarNearSize
public import Patience.ButsonMinorMomentHarperDirichlet

/-! The unconditional larger-perturbation estimate of
Harper Proposition 4, at the fixed true friable cutoff. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The true geometric kernel treats η and −η symmetrically,
with the actual complementary rational numerator. -/
theorem harperKernel_reflect_rational {q a m X : ℕ} (hq : 0<q) (ha : a≤q) (η : ℝ) :
    momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)) =
      momentIntervalKernel 1 (X/m+1) ((m:ℝ)*(((q-a:ℕ):ℝ)/(q:ℝ)-η)) := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have he : ((q-a:ℕ):ℝ)/(q:ℝ)-η= -((a:ℝ)/q+η)+((1:ℤ):ℝ) := by
    rw [Nat.cast_sub ha]
    push_cast
    field_simp
    ring
  rw [he,harperKernel_natMul_add_int]
  have hn : (m:ℝ)*(-((a:ℝ)/q+η))= -((m:ℝ)*((a:ℝ)/q+η)) := by ring
  rw [hn,momentIntervalKernel,momentIntervalKernel,AddCircle.coe_neg,norm_neg]

/-- In the large-perturbation part of an actual retained
near arc, the full geometric sum is O(Ψ log⁵X K^(-3/4)). -/
theorem harperFarNear_actual_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (q a K : ℕ) (η : ℝ) (S : Finset ℕ),
        0<q → a≤q → a.Coprime q → 16≤K → (K:ℝ)≤(X:ℝ)^((1:ℝ)/100) →
        (q:ℝ)≤(K:ℝ)*(log (X:ℝ))^12 →
        |η|≤(K:ℝ)^2*y*(log (X:ℝ))^12/(X:ℝ) →
        (∀ m∈S, m∈friables X y ∧ 1/(2*(q:ℝ))< |(m:ℝ)*η| ∧ (m:ℝ)≤(X:ℝ)/K) →
        (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
          C*((friables X y).card:ℝ)*(log (X:ℝ))^5*(K:ℝ)^(-(3:ℝ)/4) := by
  classical
  obtain ⟨C,hC,hShift⟩ := harperFarNear_shifted_sum_eventual hκ
  obtain ⟨E,hE,hScalar⟩ := minorAPScalar_polylog (show 2≤κ by omega)
  refine ⟨C*E,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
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
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hShift,hScalar,harperFarNear_size_eventual hκp,
    smoothSaddle_eventually_lower_test hκp (by norm_num) hLow,
    smoothSaddle_eventually_upper_test hκp hb0 hb1 hb,ht.eventually_ge_atTop 1,
    saddleCutoff_admissible hκp,eventually_ge_atTop (1:ℕ)]
    with X hShift hScalar hSize hαLo hαHi hlog hy hX
  dsimp only
  intro q a K η S hq haq ha hK hKX hqK hηS hS
  by_cases hEmpty : S=∅
  · subst S; simp; positivity
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := log (X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let M := (q:ℝ)*(X:ℝ)*|η|
  let H := (q:ℝ)*(K:ℝ)*M
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hK1 : (1:ℝ)≤K := by exact_mod_cast (show 1≤K by omega)
  have hK0 := zero_lt_one.trans_le hK1
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hL : 1≤L := hlog
  have hL0 : 0<L := zero_lt_one.trans_le hL
  obtain ⟨m,hm⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
  have hη0 : 0 < |η| := by
    have hh := (hS m hm).2.1
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at hh
    by_contra! h
    have he := le_antisymm h (abs_nonneg η)
    rw [he,mul_zero] at hh
    exact (not_lt_of_ge (by positivity : 0≤1/(2*(q:ℝ)))) hh
  have hM : (K:ℝ)/2≤M := by
    have hh := (hS m hm).2.1
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at hh
    have hηM := mul_le_mul_of_nonneg_right (hS m hm).2.2 (abs_nonneg η)
    have he : ((X:ℝ)/K)*|η|= M/((q:ℝ)*(K:ℝ)) := by dsimp [M]; field_simp
    rw [he] at hηM
    have hx := (lt_div_iff₀ (show 0<(q:ℝ)*(K:ℝ) by positivity)).1 (hh.trans_le hηM)
    refine le_of_eq_of_le ?_ hx.le
    field_simp
  obtain ⟨hKX',hqX,hMX,hZ,hZX⟩ := hSize q K |η| hq hK hKX hqK hη0 hηS hM
  have hSF (m : ℕ) (hm : m∈S) : m∈friables X y ∧
      1/(2*(q:ℝ))<(m:ℝ)*|η| ∧ (m:ℝ)≤(X:ℝ)/K := by
    obtain ⟨hh,hr,hb⟩ := hS m hm
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at hr
    exact ⟨hh,hr,hb⟩
  have hPos : (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)))≤
      C*Ψ*L^2/(K:ℝ)*H^(1-α) := by
    by_cases h : 0≤η
    · have he : (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) =
          ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+|η|)) := by
        rw [abs_of_nonneg h]
      rw [he]
      exact hShift q a K |η| S hq hqX ha hK hKX' hη0 hM hMX hZ hZX hSF
    · let a' := q-a
      have ha' : a'.Coprime q :=
        (Nat.coprime_self_sub_left haq).mpr ha
      have hEq : (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) =
          ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a':ℝ)/q+|η|)) := by
        apply sum_congr rfl
        intro m _
        rw [abs_of_neg (lt_of_not_ge h)]
        exact harperKernel_reflect_rational hq haq η
      rw [hEq]
      exact hShift q a' K |η| S hq hqX ha' hK hKX' hη0 hM hMX hZ hZX hSF
  have hH : H≤(K:ℝ)^5*y*L^36 := by
    have hh := mul_le_mul_of_nonneg_left hηS
      (show 0≤(q:ℝ)^2*(K:ℝ)*(X:ℝ) by positivity)
    have he : (q:ℝ)^2*(K:ℝ)*(X:ℝ)*|(η:ℝ)|=H := by dsimp [M,H]; ring
    rw [he] at hh
    refine hh.trans ?_
    have he' : (q:ℝ)^2*(K:ℝ)*(X:ℝ)*((K:ℝ)^2*y*L^12/(X:ℝ)) =
        (q:ℝ)^2*(K:ℝ)^3*y*L^12 := by field_simp
    rw [he']
    calc
      _ ≤ ((K:ℝ)*L^12)^2*(K:ℝ)^3*y*L^12 := by gcongr
      _ = _ := by ring
  have hα1 : α≤1 := by dsimp [α,y]; linarith
  have hα0 : (19:ℝ)/20≤α := hαLo
  have hp : H^(1-α)≤(K:ℝ)^((1:ℝ)/4)*(E*L)*L^2 := by
    refine (rpow_le_rpow (by dsimp [H,M]; positivity) hH (sub_nonneg.mpr hα1)).trans ?_
    rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) hy0.le]
    have hKpow : ((K:ℝ)^5)^(1-α)≤(K:ℝ)^((1:ℝ)/4) := by
      rw [←rpow_natCast,←rpow_mul hK0.le]
      apply rpow_le_rpow_of_exponent_le hK1
      norm_num
      linarith
    have hLpow : (L^36)^(1-α)≤L^2 := by
      rw [←rpow_natCast,←rpow_mul hL0.le,←rpow_natCast L 2]
      apply rpow_le_rpow_of_exponent_le hL
      norm_num
      linarith
    have hyPow : y^(1-α)≤E*L := by
      simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,
        one_rpow,zero_add,mul_one,L,y,α] using hScalar 1
    exact mul_le_mul (mul_le_mul hKpow hyPow (by positivity) (by positivity)) hLpow
      (by positivity) (by positivity)
  refine hPos.trans ((mul_le_mul_of_nonneg_left hp (by positivity : 0≤C*Ψ*L^2/(K:ℝ))).trans_eq ?_)
  have he : (K:ℝ)^((1:ℝ)/4)/(K:ℝ)=(K:ℝ)^(-(3:ℝ)/4) := by
    rw [←rpow_sub_one hK0.ne']
    norm_num
  rw [←he]
  ring

end
end Patience.Sharp
