module
public import Patience.ButsonMinorPointAPPrefixGeom
public import Patience.ButsonMinorPointWaveAP

/-! # Harper Proposition 1: actual off-zero fiber count transfer

The full shifted-residue fiber is bounded by actual right-factor
counts and the checked single-prefix estimate. The first y+1 slots
are absorbable by a literal needed scale comparison, whose proof
is still external. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- If the reference scale reaches y, all positive integers through
floor(y) are actual y-smooth, hence account for the first progression
range without a density approximation. -/
theorem minorSmooth_count_ge_floor_y {x y : ℝ} (hxy : y≤x) :
    ⌊y⌋₊ ≤ (friables ⌊x⌋₊ y).card := by
  have he : (Icc 1 ⌊y⌋₊).card = ⌊y⌋₊ := by simp [Nat.card_Icc]
  rw [← he]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn1,hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0<n := by omega
  have hny' : (n:ℝ)≤y := (Nat.le_floor_iff' hn0.ne').1 hny
  exact mem_friables_iff.mpr ⟨hny.trans (Nat.floor_mono hxy),hn0,fun p hp hd =>
    (by exact_mod_cast Nat.le_of_dvd hn0 hd : (p:ℝ)≤n).trans hny'⟩

/-- Initial slots are absorbed by the true source comparison with
an interval cutoff at least y. -/
theorem minorAPPrefix_initial_absorb {x y M : ℝ} (hy : 2≤y) (hxy : y≤x)
    (hscale : ((friables ⌊x⌋₊ y).card:ℝ)≤M) :
    y+1≤3*M := by
  have hy1 : (1:ℝ)≤y := by linarith
  have h₁ : (1:ℝ)≤(⌊y⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (n:=1) (by simpa only [Nat.cast_one] using hy1))
  have h₂ := Nat.lt_floor_add_one y
  have h₃ : (⌊y⌋₊:ℝ)≤((friables ⌊x⌋₊ y).card:ℝ) := by
    exact_mod_cast minorSmooth_count_ge_floor_y hxy
  linarith

/-- Actual off-zero envelope, transferring the checked prefix
estimate to every residue after fixing the other pair member. -/
theorem minorAPResidueEnvelope_polylog_of_scales {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r J : ℕ) [NeZero r] (A : ℝ), 0≤A →
        S⊆friables Y y →
        (Y:ℝ)<(2:ℝ)^J*((r:ℝ)*y) →
        (J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Y:ℝ)) →
        minorAPPrefixScales N J y α A →
        ((Y:ℝ)/(r:ℝ)≥y) →
        ((friables ⌊(Y:ℝ)/(r:ℝ)⌋₊ y).card:ℝ) ≤
          A*((friables N y).card:ℝ)*((Y:ℝ)/((r:ℝ)*(N:ℝ)))^α →
        (minorAPResidueEnvelope S Y r y:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)*((friables N y).card:ℝ)*
            ((Y:ℝ)/((r:ℝ)*(N:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_of_scales_geom hκ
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
  let W := (Y:ℝ)/((r:ℝ)*(N:ℝ))
  let M := A*((friables N y).card:ℝ)*W^α
  have hM : 0≤M := by dsimp [M,W]; positivity
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := by linarith
  have hlog := log_le_log (by norm_num : (0:ℝ)<2) hN2
  have hlog0 := hL.le.trans hlog
  have hC' : 0≤C*M*log (N:ℝ) := by positivity
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hinit' : y+1≤3*M := minorAPPrefix_initial_absorb hy.1 hyY hinit
  have hrow (a : ℕ) : ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤ C*M*log (N:ℝ) := by
    have hh : ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤ y+1+D*M*log (N:ℝ) := by
      simpa only [M,mul_assoc] using hpref Y a r J A hr hA hY hlast hs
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

end
end Patience.Sharp
