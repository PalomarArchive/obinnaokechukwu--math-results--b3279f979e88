module
public import Patience.ButsonMinorPointCharacterWedge
public import Patience.ButsonMinorPointCharacterGapPolylog
public import Patience.ButsonMajorHarperNormalRectangle

/-! # Literal Harper rectangle from the checked wedge and a real gap

The usual complex wedge is already proved. A separate absolute
primitive real gap is an explicit hypothesis, not a consequence of
the wedge and not asserted in this module.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The actual absolute constant of the proved ordinary complex wedge. -/
def smoothCharacterWedgeConstant : ℝ :=
  Classical.choose smoothCharacterWedge_nonreal_exclusion

theorem smoothCharacterWedgeConstant_pos : 0<smoothCharacterWedgeConstant :=
  (Classical.choose_spec smoothCharacterWedge_nonreal_exclusion).1

/-- Exact common arc/moment rectangle: m≤log(N)^2001, vertical height
2log(N)^16012 and width 5c/(4 log y). The two inequalities separately
give the complex wedge scale and the real primitive exclusion scale. -/
theorem smoothHarperZeroFree_cutoff2001_of_real_gap {g c : ℝ} (hc : 0<c)
    (hGap : ∀ (r : ℕ) [NeZero r], 3≤r → ∀ ψ : DirichletCharacter ℂ r,
      ψ.IsPrimitive → ψ≠1 → (∀ z : ZMod r, (ψ z).im=0) →
      ∀ β : ℝ, 0<β → β<1 → ψ.LFunction (β:ℂ)=0 → g≤(1-β)*log (r:ℝ))
    {κ : ℕ} (hκ : 0<κ)
    (hComplex : (5*c/4)*18015<smoothCharacterWedgeConstant*(κ:ℝ))
    (hReal : (5*c/4)*2001<g*(κ:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^16012
      ∀ (m : ℕ), 0<m → (m:ℝ)≤L^2001 → ∀ χ : DirichletCharacter ℂ m,
        χ≠1 → smoothHarperZeroFree χ (5*c/(4*log y)) (2*T) := by
  let L (N : ℕ) := log (N:ℝ)
  let M := 5*c/4
  have hM : 0<M := by unfold M; positivity
  have hW : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ ρ : ℂ,
        1-smoothCharacterWedgeConstant/log ((q:ℝ)*(|ρ.im|+4))<ρ.re →
        χ.LFunction ρ=0 → χ^2=1 ∧ ρ.im=0 :=
    (Classical.choose_spec smoothCharacterWedge_nonreal_exclusion).2
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := smoothCharacter_polylog_no_exceptional_of_primitive_gap (H:=2001) hM.le hGap hκ
    (by simpa only [Nat.cast_ofNat] using hReal)
  filter_upwards [hL.eventually_ge_atTop 3,he] with N hLN hGapN
  dsimp only
  intro m hm hmL χ hχ
  unfold smoothHarperZeroFree
  intro hm0 ρ hρ hT hz
  let l := L N
  let y := saddleCutoff κ N
  let A := (m:ℝ)*(|ρ.im|+4)
  have hl : 1<l := by unfold l; linarith
  have hll : 0<log l := log_pos hl
  have hlogy : log y = (κ:ℝ)*log l := by unfold y l L saddleCutoff; rw [log_pow]
  have hY : 0<log y := by rw [hlogy]; exact mul_pos (by exact_mod_cast hκ) hll
  have hρ' : 1-M/log y<ρ.re := by
    convert hρ using 1
    unfold M
    ring
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hA4 : 4≤A := by
    unfold A
    exact (by linarith [abs_nonneg ρ.im] : (4:ℝ)≤|ρ.im|+4).trans
      (le_mul_of_one_le_left (by positivity) hm1)
  have hlogA : 0<log A := log_pos (by linarith)
  have hT1 : (1:ℝ)≤l^16012 := one_le_pow₀ hl.le
  have hheight : |ρ.im|+4≤l^(16012+2) := by
    have ht : |ρ.im|≤2*l^16012 := hT
    have hx : (6:ℝ)≤l^2 := by
      have hh : 3≤l := hLN
      nlinarith
    rw [pow_add]
    calc
      _ ≤ 6*l^16012 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_right hx (by positivity : 0≤l^16012)).trans_eq (by ring)
  have hAL : A≤l^18015 := by
    unfold A
    have hm' : (m:ℝ)≤l^2001 := hmL
    exact (mul_le_mul hm' hheight (by positivity) (by positivity)).trans_eq (by
      rw [← pow_add])
  have hLogAL : log A≤(18015:ℝ)*log l := by
    have hh := log_le_log (by linarith : 0<A) hAL
    simpa only [log_pow,Nat.cast_ofNat] using hh
  have hwd : M/log y≤smoothCharacterWedgeConstant/log A := by
    apply (div_le_div_iff₀ hY hlogA).mpr
    rw [hlogy]
    calc
      M*log A ≤ M*(18015*log l) := mul_le_mul_of_nonneg_left hLogAL hM.le
      _ = (M*18015)*log l := by ring
      _ ≤ (smoothCharacterWedgeConstant*(κ:ℝ))*log l :=
        mul_le_mul_of_nonneg_right hComplex.le hll.le
      _ = _ := by ring
  have hρW : 1-smoothCharacterWedgeConstant/log A<ρ.re :=
    (sub_le_sub_left hwd 1).trans_lt hρ'
  obtain ⟨h₂,hρim⟩ := hW m χ hχ ρ hρW hz
  have hρre : ρ.re≤1 := by
    by_contra hh
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (lt_of_not_ge hh).le hz
  have hform : ρ=(ρ.re:ℂ) := by apply Complex.ext <;> simp [hρim]
  exact hGapN m hmL χ hχ h₂ ρ.re hρ'.le hρre (by rwa [← hform])

end
end Patience.Sharp
