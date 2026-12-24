module
public import Patience.ButsonMajorHarperBandCover
public import Mathlib.Data.Int.Interval

/-! # Counting all actual zeros used to select the left abscissa -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset
noncomputable section

theorem smoothHarperShifted_full_height_card :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ≠1 → ∀ τ T : ℝ, 1≤T → ∀ S : Finset ℂ,
      (∀ w∈S, 0<w.re ∧ w.re<1 ∧ χ.LFunction (w+(τ:ℂ)*I)=0 ∧
        |w.im|≤T+2) →
      (S.card:ℝ)≤(2*T+7)*
        (2*(Real.log (16*((m:ℝ)+1)*(|τ|+(T+3)+4)/c)/Real.log ((31/16)/(15/8)))) := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarperShifted_count_of_unit_band_cover
  refine ⟨c,hc,?_⟩
  intro m _ χ hp hχ τ T hT S hS
  let K : ℤ := ⌈T+2⌉
  let I₀ := Finset.Icc (-K) K
  let C := I₀.image (fun k : ℤ => (k:ℝ))
  let A := 2*(Real.log (16*((m:ℝ)+1)*(|τ|+(T+3)+4)/c)/Real.log ((31/16)/(15/8)))
  have hK : 0≤K := Int.ceil_nonneg (by linarith)
  have hKu : (K:ℝ)<T+3 := by
    simpa only [K,add_assoc,show (2+1:ℝ)=3 by norm_num] using Int.ceil_lt_add_one (T+2)
  have hKl : T+2≤(K:ℝ) := Int.le_ceil _
  have hI (z : ℤ) (hz : z∈I₀) : (-K:ℤ)≤z ∧ z≤K := Finset.mem_Icc.mp hz
  have hC (v : ℝ) (hv : v∈C) : |v|≤T+3 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have hL : -(K:ℝ)≤z := by exact_mod_cast (hI z hz).1
    have hR : (z:ℝ)≤K := by exact_mod_cast (hI z hz).2
    exact (abs_le.mpr ⟨hL,hR⟩).trans hKu.le
  have hCov (w : ℂ) (hw : w∈S) : ∃ v∈C, |w.im-v|≤1 := by
    have hI := abs_le.mp (hS w hw).2.2.2
    let z : ℤ := ⌊w.im⌋
    have hL : -K≤z := by
      apply Int.le_floor.mpr
      push_cast
      linarith
    have hR : z≤K := by
      have H : (z:ℝ)≤K := (Int.floor_le _).trans (hI.2.trans hKl)
      exact_mod_cast H
    refine ⟨(z:ℝ),Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ⟨hL,hR⟩,rfl⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    have H := Int.lt_floor_add_one w.im
    change w.im < (z:ℝ)+1 at H
    linarith
  have h := hJ m χ hp hχ τ (T+3) (by linarith) C S hC
    (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(hS w hw).2.2.1,hCov w hw⟩)
  have hCi : (I₀.card:ℤ) = K+1-(-K) := Int.card_Icc_of_le (-K) K (by omega)
  have hCcard : (C.card:ℝ)≤2*T+7 := by
    have H : (C.card:ℝ)≤I₀.card := by exact_mod_cast (Finset.card_image_le (s:=I₀) (f:=fun z : ℤ => (z:ℝ)))
    refine H.trans ?_
    have hCr : (I₀.card:ℝ)=(K:ℝ)+1-(-(K:ℝ)) := by exact_mod_cast hCi
    rw [hCr]
    linarith
  have hC₀ : 0<(C.card:ℝ) := by
    have hne : C.Nonempty := ⟨0,Finset.mem_image.mpr
      ⟨0,Finset.mem_Icc.mpr (by omega),by norm_num⟩⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hA : 0≤A := by
    apply nonneg_of_mul_nonneg_right _ hC₀
    have hh : 0≤(C.card:ℝ)*A := (Nat.cast_nonneg S.card).trans h
    simpa only [mul_comm] using hh
  exact h.trans (mul_le_mul_of_nonneg_right hCcard hA)

end
end Patience.Sharp
