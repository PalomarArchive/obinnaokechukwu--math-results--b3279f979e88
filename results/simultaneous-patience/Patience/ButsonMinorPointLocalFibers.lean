module
public import Patience.ButsonMinorPointLocalPrefix
public import Patience.ButsonMinorPointCenteredTransfer

/-! # Exact local-anchor pair exponents of Harper Proposition 1

The true right cutoff Y is the anchor for the scale comparisons,
so both Ψ factors are Ψ(Y,y). The exponent is the original
saddle α(N,y), and the true local comparisons remain hypotheses. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Actual off-zero envelope, transferring the checked prefix
estimate to every residue after fixing the other pair member. -/
theorem minorAPResidueEnvelope_polylog_at_local_of_scales {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r J : ℕ) [NeZero r] (A : ℝ), 0≤A →
        S⊆friables Y y →
        (Y:ℝ)<(2:ℝ)^J*((r:ℝ)*y) →
        (J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Y:ℝ)) →
        minorAPPrefixScales Y J y α A →
        ((Y:ℝ)/(r:ℝ)≥y) →
        ((friables ⌊(Y:ℝ)/(r:ℝ)⌋₊ y).card:ℝ) ≤
          A*((friables Y y).card:ℝ)*((Y:ℝ)/((r:ℝ)*(Y:ℝ)))^α →
        (minorAPResidueEnvelope S Y r y:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)*((friables Y y).card:ℝ)*
            ((Y:ℝ)/((r:ℝ)*(Y:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_at_anchor_of_scales_geom hκ
  let C := D+3/(log (2:ℝ))
  have hL : 0<log (2:ℝ) := log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hpref,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hpref hy hN
  dsimp only at hpref ⊢
  intro S Y r J _ A hA hS hY hlast hs hyY hinit
  classical
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let W := (Y:ℝ)/((r:ℝ)*(Y:ℝ))
  let M := A*((friables Y y).card:ℝ)*W^α
  have hM : 0≤M := by dsimp [M,W]; positivity
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := by linarith
  have hlog := log_le_log (by norm_num : (0:ℝ)<2) hN2
  have hlog0 := hL.le.trans hlog
  have hC' : 0≤C*M*log (N:ℝ) := by positivity
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hY0 : 0<Y := by
    have hy0 : (0:ℝ)<y := by linarith [hy.1]
    have h := (le_div_iff₀ hr0).1 hyY
    exact_mod_cast (mul_pos hy0 hr0).trans_le h
  have hinit' : y+1≤3*M := minorAPPrefix_initial_absorb hy.1 hyY hinit
  have hrow (a : ℕ) : ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤ C*M*log (N:ℝ) := by
    have hh : ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤ y+1+D*M*log (N:ℝ) := by
      simpa only [M,mul_assoc] using hpref Y a r J Y A hY0 hr hA hY hlast hs
    have hM' : 3*M≤(3/log (2:ℝ))*M*log (N:ℝ) := by
      have hv : (1:ℝ)≤log (N:ℝ)/log 2 := (le_div_iff₀ hL).2 (by simpa using hlog)
      have hj := mul_le_mul_of_nonneg_left hv (show 0≤3*M by positivity)
      calc
        _ ≤ (3*M)*(log (N:ℝ)/log 2) := by simpa only [mul_one] using hj
        _ = _ := by ring
    dsimp [C]
    nlinarith only [hh,hinit',hM']
  let B := ((friables Y y).card:ℝ)*(C*M*log (N:ℝ))
  have hB : 0≤B := by dsimp [B]; positivity
  have hsup : minorAPResidueEnvelope S Y r y ≤ ⌊B⌋₊ := by
    unfold minorAPResidueEnvelope
    apply Finset.sup_le
    intro b _
    apply Nat.le_floor
    rw [Nat.cast_sum]
    have hsY : (S.card:ℝ) ≤ ((friables Y y).card:ℝ) := by exact_mod_cast Finset.card_le_card hS
    calc
      _ ≤ ∑ _m ∈ S, (C*M*log (N:ℝ)) := Finset.sum_le_sum (fun m _ => hrow ((m:ZMod r)+b).val)
      _ ≤ B := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsY hC'
  refine ((Nat.cast_le.mpr hsup).trans (Nat.floor_le hB)).trans_eq ?_
  dsimp [B,M,W,y]
  ring


/-- The true centered progression is bounded at its actual distance
scale. The early slots are paid for by an actual Ψ comparison at V/r. -/
theorem minorCloseAP_polylog_geom_at_local_of_scales {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y m r : ℕ) (V A : ℝ), 0<Y → 0<r → 0≤A → (r:ℝ)*y≤V →
        ((m:ℝ)<3*V →
          let Y' := min Y ⌊4*V⌋₊
          ∀ J : ℕ, (Y':ℝ)<(2:ℝ)^J*((r:ℝ)*y) →
            (J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Y':ℝ)) →
            minorAPPrefixScales Y J y α A) →
        (3*V≤(m:ℝ) → minorAPCountScaleAt Y y α A ((2*V)/((r:ℝ)*y))) →
        ((friables ⌊V/(r:ℝ)⌋₊ y).card:ℝ) ≤
          A*((friables Y y).card:ℝ)*(V/((r:ℝ)*(Y:ℝ)))^α →
        ((minorSmoothProgression Y y ((m:ℝ)-V) (2*V) (m%r) r).card:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)*(V/((r:ℝ)*(Y:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_at_anchor_of_scales_geom hκ
  obtain ⟨E,hE,hAP⟩ := minorSmoothProgression_polylog_all_at_anchor_of_scale (by omega : 2≤κ)
  let C := 4*D+2*E+3/(log (2:ℝ))
  have hL : 0<log (2:ℝ) := log_pos (by norm_num)
  have hC : 0<C := by positivity
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  have hk3 : (3:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have ha : (1:ℝ)/2<1-1/(κ:ℝ) := by
    have hh := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1:ℝ)/2*κ by linarith)
    linarith
  have hb : 1-1/(κ:ℝ)<1-1/(2*(κ:ℝ)) := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) hk0).2
      (show (κ:ℝ)<2*κ by linarith)
    linarith
  have hb0 : 0<1-1/(2*(κ:ℝ)) := by linarith
  have hb1 : 1-1/(2*(κ:ℝ))<1 := by
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<2*(κ:ℝ))]
  filter_upwards [hpref,hAP,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_lower_test hk (by norm_num : (0:ℝ)<1/2) ha,
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb] with N hpref hAP hy hN hlo hup
  dsimp only at hpref hAP ⊢
  intro Y m r V A hY0 hr hA hs hedge hupper hinit
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let W := V/((r:ℝ)*(Y:ℝ))
  let M := A*((friables Y y).card:ℝ)*W^α
  have hy0 : 0<y := by linarith [hy.1]
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := by linarith
  have hV : 0<V := (mul_pos hr0 hy0).trans_le hs
  have hM : 0≤M := by dsimp [M,W]; positivity
  have hlog := log_le_log (by norm_num : (0:ℝ)<2) hN2
  have hlog0 := hL.le.trans hlog
  have hα0 : 0≤α := (by norm_num : (0:ℝ)≤1/2).trans hlo
  have hα1 : α≤1 := hup.trans hb1.le
  have hinit' : y+1≤3*M := minorAPPrefix_initial_absorb hy.1
    ((le_div_iff₀ hr0).2 (by simpa only [mul_comm] using hs)) hinit
  have hM' : 3*M≤(3/log (2:ℝ))*M*log (N:ℝ) := by
    have hv : (1:ℝ)≤log (N:ℝ)/log 2 := (le_div_iff₀ hL).2 (by simpa using hlog)
    have hj := mul_le_mul_of_nonneg_left hv (show 0≤3*M by positivity)
    calc
      _ ≤ (3*M)*(log (N:ℝ)/log 2) := by simpa only [mul_one] using hj
      _ = _ := by ring
  change ((minorSmoothProgression Y y ((m:ℝ)-V) (2*V) (m%r) r).card:ℝ) ≤
    (C*A)*((friables Y y).card:ℝ)*W^α*log (N:ℝ)
  have hei : (C*A)*((friables Y y).card:ℝ)*W^α*log (N:ℝ)=C*M*log (N:ℝ) := by
    dsimp [M]
    ring
  rw [hei]
  by_cases hm : (m:ℝ)<3*V
  · let Y' := min Y ⌊4*V⌋₊
    obtain ⟨J,hJ,hlast⟩ := minorAPPrefix_exists_cover (Y:=(Y':ℝ)) (mul_pos hr0 hy0)
    have hp := hpref Y' (m%r) r J Y A hY0 hr hA hJ hlast (hedge hm J hJ hlast)
    have hY' : (Y':ℝ)≤4*V := by
      exact (Nat.cast_le.mpr (min_le_right Y ⌊4*V⌋₊)).trans (Nat.floor_le (by positivity))
    have hD' : ((Y':ℝ)/((r:ℝ)*(Y:ℝ)))^α ≤ 4*W^α := by
      calc
        _ ≤ ((4*V)/((r:ℝ)*(Y:ℝ)))^α :=
          rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hY' (by positivity)) hα0
        _ = (4:ℝ)^α*W^α := by rw [mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one _)) (by positivity)
    have hsub := Finset.card_le_card (minorCloseAP_subset_lower_prefix Y m r (y:=y) hm)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD'
      (show 0≤D*A*((friables Y y).card:ℝ) by positivity)) hlog0
    have h' := (Nat.cast_le.mpr hsub).trans hp
    dsimp [C,M]
    nlinarith only [h',hmul,hinit',hM',mul_nonneg (by positivity : 0≤2*E) (mul_nonneg hM hlog0)]
  · have hlen : (r:ℝ)*y≤2*V := hs.trans (by linarith)
    have he := minorCloseAP_upper_eligible (not_lt.mp hm) hlen
    have h := hAP Y (m%r) r Y ((m:ℝ)-V) (2*V) A hY0 hr hA he.1 he.2 (hupper (not_lt.mp hm))
    have hE' : ((2*V)/((r:ℝ)*(Y:ℝ)))^α ≤ 2*W^α := by
      rw [mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one _)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE'
      (show 0≤E*A*((friables Y y).card:ℝ) by positivity)) hlog0
    dsimp [C,M]
    nlinarith only [h,hmul,mul_nonneg (by positivity : 0≤4*D+3/log 2) (mul_nonneg hM hlog0)]

/-- The entire actual close-pair progression envelope receives the
same conditional relative bound, multiplied by the true smooth
count at the right cutoff. -/
theorem minorAPCloseEnvelope_polylog_at_local_of_scales {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r : ℕ) (V A : ℝ), 0<Y → 0<r → 0≤A →
        S⊆friables Y y → (r:ℝ)*y≤V →
        (let Y' := min Y ⌊4*V⌋₊
          ∀ J : ℕ, (Y':ℝ)<(2:ℝ)^J*((r:ℝ)*y) →
            (J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Y':ℝ)) → minorAPPrefixScales Y J y α A) →
        minorAPCountScaleAt Y y α A ((2*V)/((r:ℝ)*y)) →
        ((friables ⌊V/(r:ℝ)⌋₊ y).card:ℝ) ≤
          A*((friables Y y).card:ℝ)*(V/((r:ℝ)*(Y:ℝ)))^α →
        (minorAPCloseEnvelope S Y r y V:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)*((friables Y y).card:ℝ)*
            (V/((r:ℝ)*(Y:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hAP⟩ := minorCloseAP_polylog_geom_at_local_of_scales hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hAP,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)] with N hAP hy hN
  dsimp only at hAP ⊢
  intro S Y r V A hY0 hr hA hS hs hedge hupper hinit
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let W := V/((r:ℝ)*(Y:ℝ))
  let B := (C*A)*((friables Y y).card:ℝ)*W^α*log (N:ℝ)
  have hy0 : 0<y := by linarith [hy.1]
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hV : 0<V := (mul_pos hr0 hy0).trans_le hs
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hYN : (0:ℝ)<Y := by exact_mod_cast hY0
  have hlog := log_nonneg hN1.le
  have hB : 0≤B := by dsimp [B,W]; positivity
  have hcard : (S.card:ℝ)≤((friables Y y).card:ℝ) := by exact_mod_cast Finset.card_le_card hS
  change (minorAPCloseEnvelope S Y r y V:ℝ) ≤ _
  unfold minorAPCloseEnvelope
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _m ∈ S, B := Finset.sum_le_sum (fun m _ =>
      hAP Y m r V A hY0 hr hA hs (fun _ => hedge) (fun _ => hupper) hinit)
    _ ≤ ((friables Y y).card:ℝ)*B := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by dsimp [B,W,y,α]; ring


end
end Patience.Sharp
