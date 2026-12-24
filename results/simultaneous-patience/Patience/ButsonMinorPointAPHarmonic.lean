module
public import Patience.ButsonMinorPointAPCount

/-! # Harper's weighted dyadic harmonic reduction

This is the remaining finite split of the source's harmonic sum
(Smooth Numbers Result 3, §2.1). The analytic smooth-count comparison
invoked as Smooth Numbers Result 2 is not postulated as a theorem. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- A closed smooth interval cutoff has a dyadic covering with
exact integer upper index floor(log y/log 2). -/
theorem minorHarmonic_cover {y : ℝ} (hy : 1≤y) :
    y<(2:ℝ)^(⌊log y/log 2⌋₊+1:ℕ) := by
  have hy0 : 0<y := zero_lt_one.trans_le hy
  have h₂ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hJ : log y/log 2 < (⌊log y/log 2⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : log y < ((⌊log y/log 2⌋₊+1:ℕ):ℝ)*log 2 := by
    exact_mod_cast (div_lt_iff₀ h₂).1 hJ
  have hp : (0:ℝ)<2^(⌊log y/log 2⌋₊+1:ℕ) := by positivity
  apply (log_lt_log_iff hy0 hp).1
  rwa [log_pow]

/-- Replace the actual harmonic contribution in each source dyadic
band by the actual smooth count at its upper endpoint, divided by
the lower endpoint. -/
theorem minorHarmonic_dyadic_le {y T : ℝ} (hy : 1≤y) (hT : 0<T) :
    (∑ m ∈ (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) ≤
      ∑ j ∈ range (⌊log y/log 2⌋₊+1),
        ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ)/((2:ℝ)^j*T) := by
  classical
  let S := (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ))
  let J : ℕ := ⌊log y/log 2⌋₊+1
  let f (j m : ℕ) : ℝ :=
    if (2:ℝ)^j*T≤(m:ℝ) ∧ (m:ℝ)<(2:ℝ)^(j+1)*T then 1/((2:ℝ)^j*T) else 0
  change (∑ m ∈ S, 1/(m:ℝ)) ≤ ∑ j ∈ range J, _
  calc
    _ ≤ ∑ m ∈ S, ∑ j ∈ range J, f j m := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hmS,hmT⟩ := Finset.mem_filter.mp hm
      have hlow : 1≤(m:ℝ)/T := by
        apply (le_div_iff₀ hT).2
        simpa using hmT.le
      obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hlow (by norm_num : (1:ℝ)<2)
      have hmup : (m:ℝ)≤T*y :=
        (Nat.le_floor_iff (by positivity : 0≤T*y)).1 (mem_friables_iff.mp hmS).1
      have hyJ : (m:ℝ)/T<(2:ℝ)^J := by
        apply (div_lt_iff₀ hT).2
        exact hmup.trans_lt (by simpa only [mul_comm] using
          mul_lt_mul_of_pos_right (minorHarmonic_cover hy) hT)
      have hjJ : j<J :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 (hj.trans_lt hyJ)
      have hband : (2:ℝ)^j*T≤(m:ℝ) ∧ (m:ℝ)<(2:ℝ)^(j+1)*T := ⟨(le_div_iff₀ hT).1 hj,(div_lt_iff₀ hT).1 hj'⟩
      have hpos : (0:ℝ)<(2:ℝ)^j*T := by positivity
      calc
        _ ≤ 1/((2:ℝ)^j*T) := one_div_le_one_div_of_le hpos hband.1
        _ = f j m := by simp [f, hband.1, hband.2]
        _ ≤ _ := Finset.single_le_sum (s := range J) (f := fun k => f k m) (fun k _ => by
          simp only [f]; split_ifs <;> positivity) (Finset.mem_range.mpr hjJ)
    _ = ∑ j ∈ range J, ∑ m ∈ S, f j m := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      let P (m : ℕ) : Prop := (2:ℝ)^j*T≤(m:ℝ) ∧ (m:ℝ)<(2:ℝ)^(j+1)*T
      change (∑ m ∈ S, if P m then 1/((2:ℝ)^j*T) else 0) ≤ _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (S.filter P).card≤(friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card by
        apply Finset.card_le_card
        intro m hm
        obtain ⟨hS,_,hmU⟩ := Finset.mem_filter.mp hm
        obtain ⟨_,hm0,hmP⟩ := mem_friables_iff.mp (Finset.mem_filter.mp hS).1
        exact mem_friables_iff.mpr ⟨Nat.le_floor hmU.le, hm0,hmP⟩)

/-- The exact finite transfer of the published count comparison. The
analytic count comparison is an explicit hypothesis, applied to the actual smooth counts of the dyadic upper endpoints. -/
theorem minorHarmonic_dyadic_scale {y T B α A : ℝ}
    (hy : 1≤y) (hT : 0<T) (hB : 0<B)
    (hscale : ∀ j ∈ range (⌊log y/log 2⌋₊+1),
      ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
        A*((friables ⌊B⌋₊ y).card:ℝ)*(((2:ℝ)^(j+1)*T)/B)^α) :
    (∑ m ∈ (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) ≤
      (A*((friables ⌊B⌋₊ y).card:ℝ)*((2*T/B)^α/T)) *
        ∑ j ∈ range (⌊log y/log 2⌋₊+1), ((2:ℝ)^j)^(α-1) := by
  classical
  apply (minorHarmonic_dyadic_le hy hT).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  refine (div_le_div_of_nonneg_right (hscale j hj) (by positivity)).trans_eq ?_
  have he : (2:ℝ)^(j+1)*T/B = (2*T/B)*2^j := by rw [pow_succ]; ring
  rw [he, mul_rpow (by positivity) (by positivity), rpow_sub (by positivity), rpow_one]
  have ht : (2:ℝ)^j ≠ 0 := by positivity
  field_simp [ht, hT.ne']

end
end Patience.Sharp
