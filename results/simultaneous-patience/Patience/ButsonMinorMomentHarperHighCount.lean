module
public import Patience.ButsonMinorMomentHarperHighCost
public import Patience.ButsonMinorMomentSpacingAbsorb
public import Patience.ButsonMinorMomentSpacingPrune
public import Patience.ButsonMinorMomentFromPacking
public import Patience.ButsonMinorPointFixedPolylog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Harper (4.2): reduce the actual high-amplitude restriction
estimate to the genuine major pointwise envelope and the already
proved fixed-polylog minor estimate. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set
noncomputable section

/-- The remaining major-arc pointwise input, a degree-one
specialization of Drappeau–Shao (2.5), on the actual wave. The
cutoff height is chosen to overlap Harper's moderate range. -/
def SmoothMomentMajorDecay (κ : ℕ) (D : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
    let Z := (log (X:ℝ))^2000
    ∀ a q : ℕ, 0<q → (q:ℝ)≤Z → a≤q → a.Coprime q →
      ∀ θ∈smoothSourceArc X Z a q,
        ‖smoothCircleWave X y θ‖ ≤ ((friables X y).card:ℝ)*
          (D*((q:ℝ)*(1+(X:ℝ)*|θ-(a:ℝ)/q|))^((1:ℝ)/40-1))

/-- The actual high-amplitude separated-value count. Only the
literal degree-one major pointwise envelope is an input; the
minor arcs, true near-center pruning, and frequency spacing
are all discharged. -/
theorem harperHigh_spaced_count_of_major_decay {κ : ℕ} (hκ : 256≤κ) {D : ℝ} (hD : 0≤D)
    (hmajor : SmoothMomentMajorDecay κ D) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ v : ℝ, (X:ℝ)^(-(1:ℝ)/10000)≤v → (log (X:ℝ))^(-(16:ℝ))≤v → v≤1 →
        ∀ T : Finset ℝ, (T : Set ℝ)⊆smoothMomentHigh X y v →
          (∀ ⦃a b : ℝ⦄, a∈T → b∈T → a≠b → (1:ℝ)/X≤‖(((a-b):ℝ):UnitAddCircle)‖) →
          (T.card:ℝ)≤C*v^(-(49:ℝ)/20) := by
  obtain ⟨C,hC,hSpacing⟩ := smoothCircleWave_large_values_spacing (A:=1)
    (show (0:ℝ)<1/200 by norm_num)
  obtain ⟨B,hB,hCost⟩ := harperHigh_cost_eventual hC hD
  obtain ⟨F,hF,hMinor⟩ := smoothCircleWave_minor_fixed_polylog_saving hκ
  refine ⟨160*C*D*(2*B)^((2:ℝ)/25),by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hLogsmall := (isLittleO_log_rpow_rpow_atTop (2000:ℝ)
    (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1)
  have hLog3 : Tendsto (fun X : ℕ => (log (X:ℝ))^3) atTop atTop :=
    (tendsto_pow_atTop (show (3:ℕ)≠0 by norm_num)).comp hl
  filter_upwards [hmajor,hCost,hMinor,ht.eventually hLogsmall,hLog3.eventually_ge_atTop (2*F),
    hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hmajor hCost hMinor hZsmall hL3 hL1 hX
  dsimp only
  intro v hv hvLo hv1 T hT hsep
  classical
  let y := saddleCutoff κ X
  let L := log (X:ℝ)
  let Z := L^2000
  let S := B*v^(-(4:ℝ))
  let Q := ⌈S⌉₊
  let Δ := (Q:ℝ)/(X:ℝ)
  let E := D*S^((1:ℝ)/40)
  let Ψ : ℝ := (friables X y).card
  let R := T.card
  have hR : Fintype.card {t // t∈T} = R := by simp [R]
  let e : Fin R ≃ {t // t∈T} := (Fintype.equivFinOfCardEq hR).symm
  let θ (r : Fin R) : ℝ := (e r).1
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX1
  have hL : 1≤L := hL1
  have hL0 := zero_lt_one.trans_le hL
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  have hθ (r : Fin R) : v*((friables X y).card:ℝ)≤‖smoothCircleWave X y (θ r)‖ :=
    (hT (e r).2).2
  have hSep (r s : Fin R) (h : r≠s) : (1:ℝ)/X≤‖(((θ r-θ s):ℝ):UnitAddCircle)‖ := by
    have hneq : θ r≠θ s := fun heq => h (e.injective (Subtype.ext heq))
    exact hsep (e r).2 (e s).2 hneq
  obtain ⟨hS,hQ,hΔ,hΔhalf,hTail,hBudget,hFinal⟩ := hCost v hv hv1
  have hSQ : S≤(Q:ℝ) := Nat.le_ceil _
  have hSΔ : S/(X:ℝ)≤Δ := div_le_div_of_nonneg_right hSQ hX0.le
  have hZ : Z≤X := by
    change ‖L^(2000:ℝ)‖≤1*‖(X:ℝ)^(1:ℝ)‖ at hZsmall
    rw [show (2000:ℝ)=((2000:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,
      norm_of_nonneg (pow_nonneg hL0.le _),norm_of_nonneg hX0.le,one_mul] at hZsmall
    exact hZsmall
  have hMinor' : ∀ t∈smoothMinorArcs true X Z,
      ‖smoothCircleWave X y t‖≤Ψ*(v^2/2) := by
    intro t ht'
    have h := hMinor Z t (pow_le_pow_right₀ hL (show 32≤2000 by norm_num)) hZ ht'
    have hP : Z^(-(7:ℝ)/400)=L^(-(35:ℝ)) := by
      dsimp [Z]
      rw [←rpow_natCast L 2000,←rpow_mul hL0.le]
      norm_num
    rw [hP] at h
    refine h.trans ?_
    change F*Ψ*L^(-(35:ℝ))≤Ψ*(v^2/2)
    have hvP : L^(-(32:ℝ))≤v^2 := by
      have hh := pow_le_pow_left₀ (rpow_nonneg hL0.le (-(16:ℝ))) hvLo 2
      rw [←rpow_natCast (L^(-(16:ℝ))) 2,←rpow_mul hL0.le] at hh
      rw [show (-(16:ℝ))*((2:ℕ):ℝ)= -(32:ℝ) by norm_num] at hh
      exact hh
    have hh : F*L^(-(35:ℝ))≤v^2/2 := by
      have he : L^(-(35:ℝ))=L^(-(32:ℝ))/(L^3) := by
        rw [←rpow_natCast L 3,←rpow_sub hL0]
        norm_num
      rw [he]
      have hp : F/(L^3)≤1/2 := by
        apply (div_le_iff₀ (by positivity : 0<L^3)).2
        change 2*F≤L^3 at hL3; linarith
      calc
        _ = (F/(L^3))*L^(-(32:ℝ)) := by ring
        _ ≤ (1/2)*v^2 := mul_le_mul hp hvP (by positivity) (by norm_num)
        _ = _ := by ring
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hh (by dsimp [Ψ]; positivity))
  have hPair : ∀ r s, ‖smoothCircleWave X y (θ r-θ s)‖ ≤
      Ψ*(v^2/2+E*(momentSpacingKernel Q X Δ (((θ r-θ s):ℝ):UnitAddCircle)).re) := by
    intro r s
    exact smoothCircleWave_spacing_domination_of_arc_bounds (show 0<X from hX)
      hD (by norm_num : (0:ℝ)≤1/40) (by norm_num) hS hSQ hSΔ hΔhalf hTail hMinor' hmajor _
  have hE : 0≤E := by dsimp [E]; positivity
  exact (hSpacing (show 0<X from hX) hQ hΔ hΔhalf hv0 hE θ hθ hSep hPair hBudget).trans hFinal

end
end Patience.Sharp
