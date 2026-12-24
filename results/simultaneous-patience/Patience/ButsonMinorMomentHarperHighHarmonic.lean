module
public import Patience.ButsonMinorMomentHarperLargeDenominator
public import Patience.ButsonMinorMomentDiscrepancyPhase

/-! Harper §4: actual high-denominator part of the positive
harmonic sum after gcd reduction. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

private theorem scaled_high_phase_error {X : ℝ} (hX : 0<X) {q d J : ℕ} (hq : 0<q)
    (hd : d∣q) (hJ : (J:ℝ)≤X^((1:ℝ)/20)) {η ξ : ℝ}
    (hη : |η|≤1/((q:ℝ)*X^((3:ℝ)/5))) (hξ : |ξ|≤(J:ℝ)*|η|) :
    |ξ|≤1/(((q/d:ℕ):ℝ)*X^((11:ℝ)/20)) := by
  have hp : 0<d := Nat.pos_of_dvd_of_pos hd hq
  have hqd : 0<q/d := Nat.div_pos (Nat.le_of_dvd hq hd) hp
  have he : X^((11:ℝ)/20)*X^((1:ℝ)/20)=X^((3:ℝ)/5) := by
    rw [←Real.rpow_add hX]
    norm_num
  calc
    _ ≤ X^((1:ℝ)/20)*(1/((q:ℝ)*X^((3:ℝ)/5))) :=
      hξ.trans (mul_le_mul hJ hη (abs_nonneg _) (Real.rpow_nonneg hX.le _))
    _ = 1/((q:ℝ)*X^((11:ℝ)/20)) := by rw [←he]; field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q d)
        (Real.rpow_nonneg hX.le _)

/-- The complete sum of actual high-denominator row harmonics is
controlled by the source power saving and the actual positive
harmonic factor. The low-denominator harmonics are not included. -/
theorem harperHighHarmonics_eventual :
    ∀ᶠ X : ℕ in atTop, ∀ M q a J : ℕ,
      (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
      0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
      (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) →
      ∀ y η : ℝ, 3≤y → y≤(X:ℝ)^((1:ℝ)/100) →
      |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
      (∑ j∈(Icc 1 J).filter (fun j : ℕ => (X:ℝ)^((9:ℝ)/20)≤((q/(j.gcd q):ℕ):ℝ)),
        ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/q+η))‖/(π*(j:ℝ)))
        ≤ ((57600*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20))*(∑ j∈Icc 1 J, 1/(π*(j:ℝ))) := by
  filter_upwards [harperLargeDenominator_friableRow_eventual,eventually_ge_atTop (1:ℕ)]
      with X hrow hX
  intro M q a J hm hMX hq hq1 ha hJ y η hy0 hy hη
  let S := (Icc 1 J).filter (fun j : ℕ => (X:ℝ)^((9:ℝ)/20)≤((q/(j.gcd q):ℕ):ℝ))
  let C := (57600*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20)
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hπ := Real.pi_pos
  have hC : 0≤C := by dsimp [C]; positivity
  have hterm (j : ℕ) (hj : j∈S) :
      ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/q+η))‖≤C := by
    let d := j.gcd q
    let k := j/d
    let q' := q/d
    have hd : d∣q := Nat.gcd_dvd_right j q
    have hjd : d∣j := Nat.gcd_dvd_left j q
    have hdpos : 0<d := Nat.gcd_pos_of_pos_right j hq
    have he : k*d=j := Nat.div_mul_cancel hjd
    have hk : k.Coprime q' := Nat.coprime_div_gcd_div_gcd hdpos
    have hkj : k≤J/d := Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hj).1).2
    obtain ⟨hc,hphase,hξ⟩ := momentHarmonic_reduced_phase hq hd ha hk hkj η
    have hqc : (X:ℝ)^((9:ℝ)/20)≤q' := (mem_filter.mp hj).2
    have hqc1 : (q':ℝ)≤(X:ℝ)^((3:ℝ)/5) :=
      (by exact_mod_cast Nat.div_le_self q d : (q':ℝ)≤q).trans hq1
    have hh : |((j:ℝ)*((a:ℝ)/q+η))-((a*k:ℕ):ℝ)/q'|≤
        1/((q':ℝ)*(X:ℝ)^((11:ℝ)/20)) := by
      rw [←he,hphase,add_sub_cancel_left]
      exact scaled_high_phase_error hx hq hd hJ hη hξ
    have hg (m : ℕ) : (((j*m:ℕ):ℝ)*((a:ℝ)/q+η)) =
        (m:ℝ)*((j:ℝ)*((a:ℝ)/q+η)) := by push_cast; ring
    simp_rw [hg]
    exact hrow M q' (a*k) hm hMX hqc hqc1 hc y _ hy0 hy hh
  change (∑ j∈S, ‖∑ m∈momentFriableRow M y,
    smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/q+η))‖/(π*(j:ℝ))) ≤ _
  calc
    _ ≤ ∑ j∈S, C*(1/(π*(j:ℝ))) := by
      exact sum_le_sum (fun j hj => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hterm j hj) (by positivity))
    _ ≤ ∑ j∈Icc 1 J, C*(1/(π*(j:ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).1) (fun j _ _ => by positivity)
    _ = _ := by rw [Finset.mul_sum]

end
end Patience.Sharp
