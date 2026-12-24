module
public import Patience.ButsonMajorHarperKernelPoles

/-! # Exact removal of finitely many genuine shifted L-function poles

This is the holomorphic remainder in the contour argument. The finite
set consists of every actual zero in the compact set, and the coefficient
at each pole uses the analytic order of the actual L-function. The
kernel pole at zero is excluded here, not silently discarded. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set Filter Real
open scoped Topology Classical
noncomputable section

private def harperPoleSum (S : Finset ℂ) (A : ℂ→ℂ) (z : ℂ) :=
  ∑ w ∈ S, A w/(z-w)

private theorem harperPoleSum_analytic {S : Finset ℂ} (A : ℂ→ℂ) {z : ℂ}
    (hz : z∉S) : AnalyticAt ℂ (harperPoleSum S A) z := by
  unfold harperPoleSum
  apply Finset.analyticAt_fun_sum
  intro w hw
  have hzw : z-w≠0 := sub_ne_zero.mpr fun h => hz (h.symm ▸ hw)
  exact analyticAt_const.div (by fun_prop) hzw

private theorem harperRemoveFinite {F A : ℂ→ℂ} {S : Finset ℂ} {K : Set ℂ}
    (hF : ∀ z∈K, z∉S → AnalyticAt ℂ F z)
    (hPole : ∀ w∈S, ∃ g : ℂ→ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, F z=A w/(z-w)+g z) :
    ∃ R : ℂ→ℂ, AnalyticOnNhd ℂ R K ∧
      EqOn F (fun z => harperPoleSum S A z+R z) (K \ (S:Set ℂ)) := by
  classical
  choose g hg he using hPole
  let R (z : ℂ) : ℂ :=
    if hz : z∈S then g z hz z-harperPoleSum (S.erase z) A z
    else F z-harperPoleSum S A z
  have hnS : ∀ w : ℂ, w∉S → ∀ᶠ z in 𝓝 w, z∉S := by
    intro w hw
    exact S.finite_toSet.isClosed.isOpen_compl.mem_nhds hw
  refine ⟨R,?_,?_⟩
  · intro w hw
    by_cases hs : w∈S
    · have hNot : ∀ᶠ z in 𝓝 w, z∉S.erase w :=
        (S.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hNe : ∀ᶠ z in 𝓝[≠] w, z≠w := self_mem_nhdsWithin
      have hEq : (fun z => g w hs z-harperPoleSum (S.erase w) A z) =ᶠ[𝓝[≠] w] R := by
        filter_upwards [he w hs,hNot.filter_mono nhdsWithin_le_nhds,hNe] with z hz hE hW
        have hns : z∉S := fun h => hE (mem_erase.mpr ⟨hW,h⟩)
        have hsum : harperPoleSum S A z=A w/(z-w)+harperPoleSum (S.erase w) A z := by
          unfold harperPoleSum
          exact (add_sum_erase _ _ hs).symm
        unfold R
        rw [dite_eq_right hns,hz,hsum]
        ring
      have hEq₀ : (fun z => g w hs z-harperPoleSum (S.erase w) A z) =ᶠ[𝓝 w] R := by
        -- Separate the center from the punctured neighborhood.
        have hh : 𝓝 w = 𝓝[≠] w ⊔ pure w := by
          rw [← nhdsWithin_singleton,← nhdsWithin_union,compl_union_self,nhdsWithin_univ]
        change ∀ᶠ z in 𝓝 w, g w hs z-harperPoleSum (S.erase w) A z=R z
        rw [hh,eventually_sup]
        exact ⟨hEq, by simp [R,hs]⟩
      exact ((hg w hs).sub (harperPoleSum_analytic A (by simp))).congr hEq₀
    · exact ((hF w hw hs).sub (harperPoleSum_analytic A hs)).congr (by
        filter_upwards [hnS w hs] with z hz
        unfold R
        rw [dite_eq_right hz]
        rfl)
  · intro z hz
    change F z=harperPoleSum S A z+R z
    unfold R
    rw [dite_eq_right (show z∉S from hz.2)]
    ring

/-- The actual shifted ordinary integrand with its exact zero-pole terms
has a holomorphic remainder across every zero in the compact set.
An independent slot is needed for the kernel pole at 0. -/
theorem smoothHarperShiftedMangoldt_finite_zero_removal {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (x τ : ℝ) (hχ : χ≠1) {K : Set ℂ}
    (hK : IsCompact K) (hK₀ : (0:ℂ)∉K) :
    ∃ S : Finset ℂ, (∀ z, z∈S ↔ z∈K ∧ χ.LFunction (z+(τ:ℂ)*Complex.I)=0) ∧
      ∃ R : ℂ→ℂ, AnalyticOnNhd ℂ R K ∧
        ∀ z∈K, z∉S →
          Complex.exp (z*(log x:ℂ))*
            smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
            (∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
              Complex.exp (w*(log x:ℂ))/w)/(z-w))+R z := by
  classical
  let F (z : ℂ) := Complex.exp (z*(log x:ℂ))*
    smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z
  let A (w : ℂ) := -((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
    Complex.exp (w*(log x:ℂ))/w
  let S := (smoothHarperShiftedLFunction_zeros_finite χ hχ τ hK).toFinset
  have hS (z : ℂ) : z∈S ↔ z∈K ∧ χ.LFunction (z+(τ:ℂ)*Complex.I)=0 := by
    simp [S]
  have hF : ∀ z∈K, z∉S → AnalyticAt ℂ F z := by
    intro z hz hs
    have hz₀ : z≠0 := fun h => hK₀ (h ▸ hz)
    have hL₀ : χ.LFunction (z+(τ:ℂ)*Complex.I)≠0 := fun h => hs ((hS z).mpr ⟨hz,h⟩)
    let W (u : ℂ) := u+(τ:ℂ)*Complex.I
    have hW : AnalyticAt ℂ W z := by unfold W; fun_prop
    have hL : AnalyticAt ℂ χ.LFunction (W z) := (χ.differentiable_LFunction hχ).analyticAt _
    have hD : AnalyticAt ℂ (fun w => smoothCharacterMangoldtLogDerivative χ (W w)) z :=
      (hL.deriv.neg.div hL hL₀).comp hW
    exact ((show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*(log x:ℂ))) z by fun_prop).mul
      hD).div analyticAt_id hz₀
  have hP : ∀ w∈S, ∃ g : ℂ→ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, F z=A w/(z-w)+g z := by
    intro w hw
    obtain ⟨hK',hzero⟩ := (hS w).mp hw
    have hw₀ : w≠0 := fun h => hK₀ (h ▸ hK')
    obtain ⟨k,_,hk⟩ := smoothHarperShiftedLFunction_order χ τ hχ hzero
    have hk' : analyticOrderAt χ.LFunction (w+(τ:ℂ)*Complex.I)=k := by
      rw [← smoothHarperShiftedLFunction_order_eq χ hχ τ w,hk]
    have hNat : analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I)=k := by
      unfold analyticOrderNatAt
      rw [hk']
      simp
    simpa only [F,A,hNat] using smoothHarperShiftedMangoldt_zero_residue χ x τ hχ hw₀ hk
  obtain ⟨R,hR,hEq⟩ := harperRemoveFinite hF hP
  exact ⟨S,hS,R,hR,fun z hz hs => hEq ⟨hz,hs⟩⟩

/-- For a primitive nonprincipal character and τ≠0, subtract every
actual L-zero pole, and also subtract the kernel pole at 0 if that
point belongs to the compact region. The remainder is analytic on
a neighborhood of the region; the two classes of poles are disjoint. -/
theorem smoothHarperShiftedMangoldt_finite_zero_and_kernel_removal {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1) (x : ℝ)
    {τ : ℝ} (hτ : τ≠0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ S : Finset ℂ, (∀ z, z∈S ↔ z∈K ∧ χ.LFunction (z+(τ:ℂ)*Complex.I)=0) ∧
      ∃ R : ℂ→ℂ, AnalyticOnNhd ℂ R K ∧
        ∀ z∈K, z∉S → z≠0 →
          Complex.exp (z*(log x:ℂ))*
            smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
            (∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
              Complex.exp (w*(log x:ℂ))/w)/(z-w))+
            (if (0:ℂ)∈K then smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I)/z else 0)+
            R z := by
  classical
  let F (z : ℂ) := Complex.exp (z*(log x:ℂ))*
    smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z
  let A₀ (w : ℂ) := -((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
    Complex.exp (w*(log x:ℂ))/w
  let B := smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I)
  let A (w : ℂ) := if w=0 then B else A₀ w
  let S := (smoothHarperShiftedLFunction_zeros_finite χ hχ τ hK).toFinset
  let T := if (0:ℂ)∈K then insert 0 S else S
  have hS (z : ℂ) : z∈S ↔ z∈K ∧ χ.LFunction (z+(τ:ℂ)*Complex.I)=0 := by
    simp [S]
  have h0 : (0:ℂ)∉S := by
    intro hz
    exact smoothHarper_LFunction_imaginary_ne_zero χ hp hτ
      (by simpa only [zero_add] using ((hS 0).mp hz).2)
  have hT (z : ℂ) : z∈T ↔ z∈S ∨ z=0 ∧ (0:ℂ)∈K := by
    unfold T
    split_ifs <;> simp_all [or_comm]
  have hF : ∀ z∈K, z∉T → AnalyticAt ℂ F z := by
    intro z hz ht
    have hz₀ : z≠0 := fun h => ht ((hT z).mpr (Or.inr ⟨h,h ▸ hz⟩))
    have hL₀ : χ.LFunction (z+(τ:ℂ)*Complex.I)≠0 := fun h =>
      ht ((hT z).mpr (Or.inl ((hS z).mpr ⟨hz,h⟩)))
    let W (u : ℂ) := u+(τ:ℂ)*Complex.I
    have hW : AnalyticAt ℂ W z := by unfold W; fun_prop
    have hL : AnalyticAt ℂ χ.LFunction (W z) := (χ.differentiable_LFunction hχ).analyticAt _
    have hD : AnalyticAt ℂ (fun w => smoothCharacterMangoldtLogDerivative χ (W w)) z :=
      (hL.deriv.neg.div hL hL₀).comp hW
    exact ((show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*(log x:ℂ))) z by fun_prop).mul
      hD).div analyticAt_id hz₀
  have hP : ∀ w∈T, ∃ g : ℂ→ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, F z=A w/(z-w)+g z := by
    intro w hw
    rcases (hT w).mp hw with hwS | ⟨rfl,_⟩
    · have hw₀ : w≠0 := fun h => h0 (h ▸ hwS)
      obtain ⟨_,hzero⟩ := (hS w).mp hwS
      obtain ⟨k,_,hk⟩ := smoothHarperShiftedLFunction_order χ τ hχ hzero
      have hk' : analyticOrderAt χ.LFunction (w+(τ:ℂ)*Complex.I)=k := by
        rw [← smoothHarperShiftedLFunction_order_eq χ hχ τ w,hk]
      have hNat : analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I)=k := by
        unfold analyticOrderNatAt
        rw [hk']
        simp
      simpa only [F,A,A₀,ite_eq_right hw₀,hNat] using
        smoothHarperShiftedMangoldt_zero_residue χ x τ hχ hw₀ hk
    · simpa only [F,A,B,ite_eq_left (rfl : (0:ℂ)=0),sub_zero] using
        smoothHarperShiftedMangoldt_kernel_residue χ hp hχ x hτ
  obtain ⟨R,hR,hEq⟩ := harperRemoveFinite hF hP
  refine ⟨S,hS,R,hR,?_⟩
  intro z hz hs hne
  have hRT := hEq (show z∈K \ (T:Set ℂ) from
    ⟨hz,fun h => ((hT z).mp h).elim hs (fun h₀ => hne h₀.1)⟩)
  change F z=harperPoleSum T A z+R z at hRT
  have hSA : harperPoleSum S A z=harperPoleSum S A₀ z := by
    unfold harperPoleSum
    apply sum_congr rfl
    intro w hw
    have hn : w≠0 := fun e => h0 (e ▸ hw)
    simp [A,hn]
  have hE : harperPoleSum T A z=harperPoleSum S A₀ z+
      (if (0:ℂ)∈K then B/z else 0) := by
    by_cases h : (0:ℂ)∈K
    · have hh : harperPoleSum (insert 0 S) A z=B/z+harperPoleSum S A z := by
        unfold harperPoleSum
        simp [sum_insert h0,A]
      rw [show T=insert 0 S by unfold T; simp [h],hh,hSA,ite_eq_left h,add_comm]
    · rw [show T=S by unfold T; simp [h],hSA,ite_eq_right h,add_zero]
  rw [hE] at hRT
  exact hRT

end
end Patience.Sharp
