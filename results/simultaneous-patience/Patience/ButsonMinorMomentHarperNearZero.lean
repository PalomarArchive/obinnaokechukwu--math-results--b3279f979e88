module
public import Patience.ButsonMinorMomentHarperNearHarmonic
public import Patience.ButsonMinorMomentHarperFarPair

/-! The principal residue in the small-perturbation region of
Harper Proposition 4, with the true power and denominator. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- At an actual divisible index m and a small phase perturbation,
the exact geometric kernel has the source inverse-height bound. -/
theorem harperNear_zero_kernel {X q a m : ℕ} (hq : 0<q) (hm : 0<m) (hd : q∣m)
    {η : ℝ} (hη : |(m:ℝ)*η|≤1/(2*(q:ℝ))) :
    momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)) ≤
      (2*(X:ℝ)/(1+(X:ℝ)*|η|))/(m:ℝ) := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  let z : ℤ := (m:ℤ)*(a:ℤ)
  have hz : (q:ℤ)∣z := by
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd : (q:ℤ)∣(m:ℤ)) _
  have he : (m:ℝ)*((a:ℝ)/(q:ℝ)+η)=(z:ℝ)/(q:ℝ)+(m:ℝ)*η := by
    dsimp [z]
    push_cast
    ring
  have hNorm := (minorRationalPhase_perturb (z:=z) hq hη).1 hz
  have hAbs : |(m:ℝ)*η|=(m:ℝ)*|η| := by rw [abs_mul,abs_of_nonneg hm0.le]
  have hK := momentIntervalKernel_le_length 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))
  rw [Nat.add_sub_cancel] at hK
  have hReal : ((X/m:ℕ):ℝ)≤(X:ℝ)/m := (le_div_iff₀ hm0).2
    (by exact_mod_cast Nat.div_mul_le_self X m)
  by_cases h : (X:ℝ)*|η|≤1
  · refine (hK.trans hReal).trans (div_le_div_of_nonneg_right ?_ hm0.le)
    apply (le_div_iff₀ (by positivity : 0<1+(X:ℝ)*|η|)).2
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X : (0:ℝ)≤X)]
  · have hη0 : 0 < |η| := by
      by_contra! hh
      have h0 := le_antisymm hh (abs_nonneg η)
      rw [h0,mul_zero] at h
      exact h (by norm_num)
    have hn : 0<(m:ℝ)*|η| := mul_pos hm0 hη0
    rw [he,momentIntervalKernel,hNorm,hAbs,ite_eq_right hn.ne']
    refine (min_le_right _ _).trans ?_
    rw [mul_comm (m:ℝ),←div_div]
    apply div_le_div_of_nonneg_right _ hm0.le
    apply (div_le_div_iff₀ hη0 (by positivity)).2
    nlinarith only [lt_of_not_ge h]

/-- The actual sum over the divisible near indices is bounded by
Ψ(X,y) log X (qK)^(1−α)/(q(1+X|η|)). -/
theorem harperNear_zero_weight_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (q a : ℕ) (K η : ℝ) (S : Finset ℕ), 0<q → 2≤K →
        (∀ m∈S, m∈friables X y ∧ q∣m ∧ (X:ℝ)/(y*K)<(m:ℝ) ∧
          (m:ℝ)≤(X:ℝ)/K ∧ |(m:ℝ)*η|≤1/(2*(q:ℝ))) →
        (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
          C*((friables X y).card:ℝ)*log (X:ℝ)*((q:ℝ)*K)^(1-α)/
            ((q:ℝ)*(1+(X:ℝ)*|η|)) := by
  classical
  obtain ⟨C,hC,hHarm⟩ := harperNear_harmonic_eventual hκ
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hHarm,saddleCutoff_admissible (show 0<κ by omega),
    eventually_ge_atTop (1:ℕ)] with X hHarm hy hX
  dsimp only
  intro q a K η S hq hK hS
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let T := (X:ℝ)/((q:ℝ)*y*K)
  let U := (friables ⌊T*y⌋₊ y).filter (fun n : ℕ => T<(n:ℝ))
  let V := S.image (fun m => m/q)
  let W := 2*(X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|η|))
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hK0 : 0<K := by linarith
  have hWX : 0≤W := by dsimp [W]; positivity
  have hV : V⊆U := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hMF,hd,hMlo,hMup,_⟩ := hS m hm
    obtain ⟨_,hM0,hMP⟩ := mem_friables_iff.mp hMF
    have hN0 : 0<m/q := Nat.div_pos (Nat.le_of_dvd hM0 hd) hq
    have he : ((m/q:ℕ):ℝ)*(q:ℝ)=m := by exact_mod_cast Nat.div_mul_cancel hd
    have hLo : T<((m/q:ℕ):ℝ) := by
      have hh : T=(X:ℝ)/(y*K)/(q:ℝ) := by dsimp [T]; rw [div_div]; congr 1; ring
      rw [hh]
      apply (div_lt_iff₀ hq0).2
      rwa [he]
    have hHi : ((m/q:ℕ):ℝ)≤T*y := by
      have hTy : T*y=((X:ℝ)/K)/(q:ℝ) := by dsimp [T]; field_simp
      rw [hTy,le_div_iff₀ hq0,he]
      exact hMup
    refine mem_filter.mpr ⟨mem_friables_iff.mpr ⟨Nat.le_floor hHi,hN0,?_⟩,hLo⟩
    intro p hp hd'
    exact hMP p hp (hd'.trans (Nat.div_dvd_of_dvd hd))
  have hinj : Set.InjOn (fun m : ℕ => m/q) (S : Set ℕ) := by
    intro A hA B hB h
    have hA' := Nat.div_mul_cancel (hS A hA).2.1
    have hB' := Nat.div_mul_cancel (hS B hB).2.1
    exact hA'.symm.trans ((congrArg (fun n : ℕ => n*q) h).trans hB')
  have hterm (m : ℕ) (hm : m∈S) : momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)) ≤
      W*(1/((m/q:ℕ):ℝ)) := by
    obtain ⟨hMF,hd,_,_,hη⟩ := hS m hm
    have hM0 := (mem_friables_iff.mp hMF).2.1
    have hN0 : (0:ℝ)<(m/q:ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hM0 hd) hq
    have he : ((m/q:ℕ):ℝ)*(q:ℝ)=m := by exact_mod_cast Nat.div_mul_cancel hd
    refine (harperNear_zero_kernel hq hM0 hd hη).trans_eq ?_
    rw [←he]
    dsimp [W]
    field_simp
  refine (sum_le_sum hterm).trans ?_
  have hEq : (∑ n∈V,1/(n:ℝ)) = ∑ m∈S,1/((m/q:ℕ):ℝ) := by
    exact sum_image hinj
  rw [←mul_sum,←hEq]
  have hh := (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by positivity)).trans (hHarm q K hq hK)
  refine (mul_le_mul_of_nonneg_left hh hWX).trans_eq ?_
  dsimp [W,y,α]
  field_simp

end
end Patience.Sharp
