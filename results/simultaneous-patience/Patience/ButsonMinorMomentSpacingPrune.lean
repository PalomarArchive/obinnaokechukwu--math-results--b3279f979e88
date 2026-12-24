module
public import Patience.ButsonMinorMomentSpacingDominance
public import Patience.ButsonAnalyticMajorGeometry

/-! Harper §4 pruning from the literal major-arc height to the
positive rational spacing kernel, including period wrapping. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set
noncomputable section

/-- The source wave is unchanged by translating a phase by an integer. -/
theorem smoothCircleWave_add_int (N : ℕ) (y θ : ℝ) (k : ℤ) :
    smoothCircleWave N y (θ+k) = smoothCircleWave N y θ := by
  unfold smoothCircleWave
  apply sum_congr rfl
  intro n _
  rw [mul_add]
  let m : ℤ := (n:ℤ)*k
  have hm : (m:ℝ)=(n:ℝ)*k := by simp [m]
  rw [←hm]
  unfold smoothCircleChar
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  have he : Complex.exp (2*(Real.pi:ℂ)*Complex.I*((m:ℝ):ℂ))=1 := by
    rw [Complex.ofReal_intCast,mul_comm _ (m:ℂ),Complex.exp_int_mul_two_pi_mul_I]
  rw [he,mul_one]

private theorem spacing_coe_add_int (x : ℝ) (k : ℤ) :
    ((x+(k:ℝ):ℝ):UnitAddCircle)=(x:UnitAddCircle) := by
  have hk : ((k:ℝ):UnitAddCircle)=0 := by
    rw [show (k:ℝ)=k • (1:ℝ) by simp [zsmul_eq_mul],AddCircle.coe_zsmul,
      AddCircle.coe_period,zsmul_zero]
  rw [AddCircle.coe_add,hk,add_zero]

/-- For the actual circle wave, arbitrary real phases (not only a
chosen representative) satisfy the pruned kernel pointwise majorant
from the source major and minor estimates. -/
theorem smoothCircleWave_spacing_domination_of_arc_bounds {N Q : ℕ} (hN : 0<N)
    {y Z γ D ε S Δ : ℝ} (hD : 0≤D) (hε : 0≤ε) (hε1 : ε≤1)
    (hS : 0<S) (hSQ : S≤Q) (hmetric : S/(N:ℝ)≤Δ) (hhalf : Δ≤1/2)
    (hbudget : D*S^(ε-1)≤γ^2/2)
    (hminor : ∀ θ∈smoothMinorArcs true N Z,
      ‖smoothCircleWave N y θ‖≤((friables N y).card:ℝ)*(γ^2/2))
    (hmajor : ∀ a q : ℕ, 0<q → (q:ℝ)≤Z → a≤q → a.Coprime q →
      ∀ θ∈smoothSourceArc N Z a q,
      ‖smoothCircleWave N y θ‖≤((friables N y).card:ℝ)*
        (D*((q:ℝ)*(1+(N:ℝ)*|θ-(a:ℝ)/q|))^(ε-1))) (θ : ℝ) :
    ‖smoothCircleWave N y θ‖≤((friables N y).card:ℝ)*(γ^2/2+
      D*S^ε*(momentSpacingKernel Q N Δ (θ:UnitAddCircle)).re) := by
  let u : ℝ := Int.fract θ
  have hu : u∈Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hθu : θ=u+((⌊θ⌋:ℤ):ℝ) := by exact (Int.fract_add_floor θ).symm
  have hW : smoothCircleWave N y θ=smoothCircleWave N y u := by
    exact (congrArg (smoothCircleWave N y) hθu).trans (smoothCircleWave_add_int N y u ⌊θ⌋)
  have hC : (θ:UnitAddCircle)=(u:UnitAddCircle) := (congrArg (fun x : ℝ => (x:UnitAddCircle)) hθu).trans (spacing_coe_add_int u ⌊θ⌋)
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hP : (0:ℝ)≤(friables N y).card := by positivity
  have hK := momentSpacingKernel_real_nonneg Q hN'.le Δ (u:UnitAddCircle)
  have hDS : 0≤D*S^ε := mul_nonneg hD (Real.rpow_nonneg hS.le _)
  rw [hW,hC]
  have hpush (h : ‖smoothCircleWave N y u‖≤((friables N y).card:ℝ)*(γ^2/2)) :
      ‖smoothCircleWave N y u‖≤((friables N y).card:ℝ)*(γ^2/2+
        D*S^ε*(momentSpacingKernel Q N Δ (u:UnitAddCircle)).re) := h.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hDS hK)) hP)
  by_cases hM : u∈smoothMajorArcs true N Z
  · have hex : ∃ q a : ℕ, 0<q ∧ (q:ℝ)≤Z ∧ a≤q ∧ a.Coprime q ∧
        u∈smoothSourceArc N Z a q := by
      simp only [smoothMajorArcs,Set.mem_iUnion] at hM
      obtain ⟨q,a,hh⟩ := hM
      split at hh
      next hd =>
        obtain ⟨hq,hqZ,ha,hcop⟩ := hd
        have ha' : a≤q := by rcases ha with h | ⟨_,h⟩ <;> omega
        exact ⟨q,a,hq,hqZ,ha',hcop,hh⟩
      next => exact False.elim hh
    obtain ⟨q,a,hq,hqZ,ha,hcop,hArc⟩ := hex
    let η := u-(a:ℝ)/q
    let H := (q:ℝ)*(1+(N:ℝ)*|η|)
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    have hq0 : (0:ℝ)<q := by linarith
    have hNη : 0≤(N:ℝ)*|η| := by positivity
    have hHq : (q:ℝ)≤H := by dsimp [H]; nlinarith [mul_nonneg hq0.le hNη]
    have hH : 0<H := hq0.trans_le hHq
    have hh := hmajor a q hq hqZ ha hcop u hArc
    change ‖smoothCircleWave N y u‖≤((friables N y).card:ℝ)*(D*H^(ε-1)) at hh
    by_cases hs : H≤S
    · have hqQ : q≤Q := by exact_mod_cast (hHq.trans (hs.trans hSQ))
      have hηH : (N:ℝ)*|η|≤H := by
        dsimp [H]
        nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hNη]
      have hη : |η|≤Δ := by
        have hηS : |η|≤S/(N:ℝ) := (le_div_iff₀ hN').2 (by
          simpa only [mul_comm] using hηH.trans hs)
        exact hηS.trans hmetric
      have hphase : u=(a:ℝ)/q+η := by dsimp [η]; ring
      have hkernel := momentSpacingKernel_dominates_arc hq hqQ a hN'.le hη hhalf
      rw [←hphase] at hkernel
      change 1/H≤_ at hkernel
      have hM' : H^(ε-1)≤S^ε*(momentSpacingKernel Q N Δ (u:UnitAddCircle)).re := by
        rw [Real.rpow_sub_one hH.ne']
        calc
          _ ≤ S^ε/H :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow hH.le hs hε) hH.le
          _ = S^ε*(1/H) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hkernel (Real.rpow_nonneg (hH.le.trans hs) _)
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ hP)
      have hh' := mul_le_mul_of_nonneg_left hM' hD
      rw [←mul_assoc] at hh'
      exact hh'.trans (le_add_of_nonneg_left (by positivity))
    · apply hpush
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ hP)
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hS (le_of_not_ge hs) (sub_nonpos.mpr hε1)) hD).trans hbudget
  · exact hpush (hminor u ⟨hu,hM⟩)

end
end Patience.Sharp
