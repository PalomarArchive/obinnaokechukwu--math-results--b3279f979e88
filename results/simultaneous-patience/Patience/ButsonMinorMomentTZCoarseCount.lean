module
public import Patience.ButsonMajorHarperJensen

/-! A coarse unconditional count for the bounded-height or wide
horizontal-margin regimes outside the source fine detector. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Real
noncomputable section

theorem source_tz_right_half_coarse_count :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ Y : ℝ, 1≤Y → ∀ Z : Finset ℂ,
      (∀ ρ∈Z, (1/2:ℝ)≤ρ.re ∧ |ρ.im|≤Y ∧ χ.LFunction ρ=0) →
      ∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤ C*((q:ℝ)*Y)^2 := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarper_LFunction_right_band_multiplicity
  let D := Real.log ((31/16)/(15/8))
  have hD : 0<D := Real.log_pos (by norm_num)
  let C := 1568/(c*D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q _ χ hχ Y hY Z hZ
  let V := Finset.Icc ⌊-Y⌋ ⌊Y⌋
  let N (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  let P := (224/(c*D))*((q:ℝ)*Y)
  let S (k : ℤ) := Z.filter fun ρ => |ρ.im-(k:ℝ)|≤1
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hq0 : 0<(q:ℝ) := zero_lt_one.trans_le hq1
  have hV (k : ℤ) (hk : k∈V) : |(k:ℝ)|≤Y+1 := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hk
    have ha' : (⌊-Y⌋:ℝ)≤(k:ℝ) := by exact_mod_cast ha
    have hb' : (k:ℝ)≤(⌊Y⌋:ℝ) := by exact_mod_cast hb
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (-Y)],by linarith [Int.floor_le Y]⟩
  have hCard : (V.card:ℝ)≤7*Y := by
    have hV' : ⌊-Y⌋≤⌊Y⌋+1 := (Int.floor_le_floor (by linarith)).trans (by omega)
    have he := Int.card_Icc_of_le ⌊-Y⌋ ⌊Y⌋ hV'
    have he' : (V.card:ℝ)=((⌊Y⌋:ℤ):ℝ)+1-((⌊-Y⌋:ℤ):ℝ) := by exact_mod_cast he
    rw [he']
    linarith [Int.floor_le Y, Int.lt_floor_add_one (-Y)]
  have hOne (ρ : ℂ) (hρ : ρ∈Z) : ρ.re≤1 := by
    by_contra! h
    have hh := (hZ ρ hρ).2.2
    rw [χ.LFunction_eq_LSeries h] at hh
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ h hh
  have hS (k : ℤ) (hk : k∈V) : ∑ ρ∈S k,N ρ ≤ P := by
    have hBound := hJ q χ hχ (k:ℝ) (S k) (fun ρ hρ => by
      obtain ⟨hh,hq'⟩ := mem_filter.mp hρ
      exact ⟨(hZ ρ hh).1,hOne ρ hh,hq'⟩)
    rw [Nat.cast_sum] at hBound
    change (∑ ρ∈S k,N ρ)≤Real.log (16*((q:ℝ)+1)*(|(k:ℝ)|+4)/c)/D at hBound
    have hNum : 16*((q:ℝ)+1)*(|(k:ℝ)|+4)/c ≤ (224/c)*((q:ℝ)*Y) := by
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hc]
      have h1 : (q:ℝ)+1≤2*q := by linarith
      have h2 : |(k:ℝ)|+4≤7*Y := by linarith [hV k hk]
      nlinarith [mul_le_mul h1 h2 (show 0≤|(k:ℝ)|+4 by positivity)
        (show 0≤(2:ℝ)*q by positivity)]
    have ha0 : 0<16*((q:ℝ)+1)*(|(k:ℝ)|+4)/c := by positivity
    refine hBound.trans ?_
    refine (div_le_div_of_nonneg_right
      ((Real.log_le_sub_one_of_pos ha0).trans (by linarith : _≤16*((q:ℝ)+1)*(|(k:ℝ)|+4)/c))
      hD.le).trans ?_
    dsimp [P]
    exact (div_le_div_of_nonneg_right hNum hD.le).trans_eq (by ring)
  have hCover (ρ : ℂ) (hρ : ρ∈Z) : ∃ k∈V, ρ∈S k := by
    let k := ⌊ρ.im⌋
    obtain ⟨ha,hb⟩ := abs_le.mp (hZ ρ hρ).2.1
    refine ⟨k,Finset.mem_Icc.mpr ⟨Int.floor_le_floor ha,Int.floor_le_floor hb⟩,
      mem_filter.mpr ⟨hρ,?_⟩⟩
    change |Int.fract ρ.im|≤1
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg ρ.im],
      (Int.fract_lt_one ρ.im).le⟩
  change (∑ ρ∈Z,N ρ)≤C*((q:ℝ)*Y)^2
  calc
    _ ≤ ∑ ρ∈Z, ∑ k∈V, if ρ∈S k then N ρ else 0 := by
      apply sum_le_sum
      intro ρ hρ
      obtain ⟨k,hk,hk'⟩ := hCover ρ hρ
      have hh := single_le_sum (s:=V) (f:=fun k => if ρ∈S k then N ρ else 0)
        (fun i _ => by split <;> positivity) hk
      rwa [ite_eq_left hk'] at hh
    _ = ∑ k∈V, ∑ ρ∈S k,N ρ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [show S k=Z.filter (fun ρ => ρ∈S k) from by
        ext ρ
        simp only [mem_filter,S]
        tauto, sum_filter]
      exact sum_congr rfl (fun ρ hρ => by simp [hρ])
    _ ≤ ∑ _k∈V,P := sum_le_sum (fun k hk => hS k hk)
    _ = (V.card:ℝ)*P := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (7*Y)*P := mul_le_mul_of_nonneg_right hCard (by dsimp [P]; positivity)
    _ ≤ (7*((q:ℝ)*Y))*P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hq1) (by norm_num))
      (by dsimp [P]; positivity)
    _ = _ := by dsimp [C,P]; ring

end
end Patience.Sharp
end
