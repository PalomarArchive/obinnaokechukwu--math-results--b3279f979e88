module
public import Patience.ButsonMinorMomentHarperFarPair
public import Patience.ButsonMinorMomentHarperParameters
public import Patience.ButsonMinorMomentHarperDirichlet
public import Patience.ButsonMinorMomentHarperDiscarded

/-! Harper Proposition 3, the actual large-value pair localization
after removing the two independently proved small terms. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The actual near large-value window, written on one period.
The right endpoint rational center 1/1 is retained. -/
def harperMomentNear (X : ℕ) (y K θ : ℝ) : Prop :=
  ∃ a q : ℕ, 0<q ∧ a≤q ∧ a.Coprime q ∧
    (q:ℝ)≤K*(log (X:ℝ))^12 ∧
    |Int.fract θ-(a:ℝ)/q|≤K^2*y*(log (X:ℝ))^12/(X:ℝ)

open Classical in
/-- Harper Proposition 3 for the actual uniform large-value phase
family at the fixed polylog cutoff. Only the retained near-arc
geometric sum remains on the right. -/
theorem harperMoment_localized_pairs_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ v₀ : ℝ, 0<v₀ ∧ v₀≤1 ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (R : ℕ) (v : ℝ) (θ : Fin R→ℝ),
        (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤v₀ →
        (∀ r, v*((friables X y).card:ℝ)≤‖smoothCircleWave X y (θ r)‖) →
        let K : ℝ := (⌊((1/v)*log (X:ℝ))^10⌋₊:ℝ)
        let W : ℝ := (X:ℝ)/(y*K)
        let B : ℝ := v^3*(X:ℝ)
        (v^2/2)*(R:ℝ)^2*((friables X y).card:ℝ) ≤
          ∑ r : Fin R,∑ s : Fin R,
            if harperMomentNear X y K (θ r-θ s) then
              (∑ m∈(minorOrderedPairs X y B W).image Prod.fst,
                momentIntervalKernel 1 (X/m+1) ((m:ℝ)*(θ r-θ s)))
            else 0 := by
  classical
  obtain ⟨C,hC,hFar⟩ := harperFar_pair_eventual hκ
  obtain ⟨v₀,hv₀,hv₁,hDisc⟩ := harperDiscarded_fraction_eventual hκ
  refine ⟨v₀,hv₀,hv₁,?_⟩
  have hp : 0<κ := by omega
  filter_upwards [hFar,hDisc,harperLocalization_parameters_eventual hp C hC.le,
    eventually_ge_atTop (1:ℕ),saddleCutoff_admissible hp]
    with X hFar hDisc hParam hX hy
  dsimp only
  intro R v θ hv hvsmall hLarge
  let y := saddleCutoff κ X
  let K : ℝ := (⌊((1/v)*log (X:ℝ))^10⌋₊:ℝ)
  let W : ℝ := (X:ℝ)/(y*K)
  let T := ⌊W⌋₊
  let B := v^3*(X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let S := (minorOrderedPairs X y B W).image Prod.fst
  let P (r s : Fin R) : Prop := harperMomentNear X y K (θ r-θ s)
  let g (r s : Fin R) : ℝ :=
    ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*(θ r-θ s))
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  obtain ⟨hK,hKX,hW,hWB,hTX,hTW,hErr⟩ := hParam v hv (hvsmall.trans hv₁)
  have hKX' : K≤(X:ℝ)^((1:ℝ)/10) := hKX.trans
    (rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hS (m : ℕ) (hm : m∈S) : m∈friables X y ∧ T<m ∧ (m:ℝ)≤(X:ℝ)/K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hf := mem_filter.mp hp
    have hh := mem_product.mp hf.1
    have hMW : W<(p.1:ℝ) := hf.2.2.2.2.1
    have hMT : T<p.1 := by
      have htW : (T:ℝ)≤W := Nat.floor_le (by linarith)
      exact_mod_cast htW.trans_lt hMW
    have hLy : (p.1:ℝ)≤W*y := minorOrderedPairs_left_le hW hp
    have he : W*y=(X:ℝ)/K := by
      have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
      dsimp [W]
      field_simp
    exact ⟨hh.1,hMT,hLy.trans_eq he⟩
  have hFar' (r s : Fin R) (hn : ¬P r s) : g r s≤Ψ*(v^2/4) := by
    let x := θ r-θ s
    let u := Int.fract x
    have hu : u∈Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    have hx : x=u+((⌊x⌋:ℤ):ℝ) := (Int.fract_add_floor x).symm
    obtain ⟨a,q,hq,haq,hcop,hqX,happrox⟩ := harperDirichlet_approximation
      (one_le_rpow hX1 (show (0:ℝ)≤3/5 by norm_num)) hu
    let η := u-(a:ℝ)/q
    have hfar : K*(log (X:ℝ))^12≤q ∨ K^2*y*(log (X:ℝ))^12/(X:ℝ)≤|η| := by
      by_contra! hbad
      exact hn ⟨a,q,hq,haq,hcop,hbad.1.le,hbad.2.le⟩
    have hTw : (X:ℝ)/(2*y*K)≤T := by
      change W/2≤(T:ℝ) at hTW
      rw [show (X:ℝ)/(2*y*K)=W/2 by dsimp [W]; rw [div_div]; congr 1; ring]
      exact hTW
    have hBound := hFar T q a K η S hK hKX' hTX hTw hS hq hqX hcop happrox hfar
    have hφ : (a:ℝ)/q+η=u := by dsimp [η]; ring
    rw [hφ] at hBound
    have hSame : g r s = ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*u) := by
      apply sum_congr rfl
      intro m _
      change momentIntervalKernel 1 (X/m+1) ((m:ℝ)*x)=_
      exact (congrArg (fun t : ℝ => momentIntervalKernel 1 (X/m+1) ((m:ℝ)*t)) hx).trans
        (harperKernel_natMul_add_int 1 (X/m+1) m u ⌊x⌋)
    rw [hSame]
    exact hBound.trans (by
      change C*(log (X:ℝ))^2*K^(-(7:ℝ)/20)≤v^2/4 at hErr
      have hh := mul_le_mul_of_nonneg_left hErr (show 0≤Ψ by dsimp [Ψ]; positivity)
      refine le_trans (le_of_eq ?_) hh
      change C*Ψ*(log (X:ℝ))^2*K^(-(7:ℝ)/20)=Ψ*(C*(log (X:ℝ))^2*K^(-(7:ℝ)/20))
      ring)
  have hh := smoothCircleWave_large_values_factor_rows (show 0<X from hX) y v B W
    hv0 hW hWB θ hLarge
  have hDiscard := mul_le_mul_of_nonneg_left (hDisc v hv0 hvsmall) (sq_nonneg (R:ℝ))
  have hSum : (∑ r : Fin R,∑ s : Fin R,g r s)≤
      (∑ r : Fin R,∑ s : Fin R,if P r s then g r s else 0)+
        (R:ℝ)^2*(Ψ*(v^2/4)) := by
    refine (sum_le_sum (fun r _ => sum_le_sum (fun s _ =>
      (show g r s≤ (if P r s then g r s else 0)+Ψ*(v^2/4) by
        split_ifs with h
        · exact le_add_of_nonneg_right (by positivity)
        · simpa only [zero_add] using hFar' r s h)))).trans_eq ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    ring
  have hh' : v^2*(R:ℝ)^2*Ψ≤
      (∑ r : Fin R,∑ s : Fin R,g r s)+
      (R:ℝ)^2*((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card := by
    change _≤_ at hh
    have he : (∑ m∈S,∑ r : Fin R,∑ s : Fin R,
        momentIntervalKernel 1 (X/m+1) ((m:ℝ)*(θ r-θ s))) =
          ∑ r : Fin R,∑ s : Fin R,g r s := by
      rw [Finset.sum_comm (s:=S) (t:=(univ : Finset (Fin R)))]
      apply sum_congr rfl
      intro r _
      rw [Finset.sum_comm (s:=S) (t:=(univ : Finset (Fin R)))]
    simpa only [S,he] using hh
  change (v^2/2)*(R:ℝ)^2*Ψ≤∑ r : Fin R,∑ s : Fin R, if P r s then g r s else 0
  change (R:ℝ)^2*((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card ≤ _ at hDiscard
  nlinarith only [hh',hDiscard,hSum]

end
end Patience.Sharp
