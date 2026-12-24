module
public import Patience.TourMassWitness
public import Patience.SimultaneousLimit

/-! # The midpoint identity along a family of actual extremal-scale games -/
open Filter Real Set
open scoped Topology
namespace Patience
noncomputable section

/-- Select actual tour games in every sufficiently large dimension, retaining
their strategy vectors and value. No assumption on an extremizing game. -/
public theorem exists_mass_game_sequence {q : ℕ} (hq : 0<q) :
    ∃ g : (n : ℕ) → MassGame n, (∀ᶠ n : ℕ in atTop, (g n).Valid q) ∧
      Tendsto (fun n : ℕ => (g n).mass^(1/(n:ℝ))/√(n:ℝ)) atTop (𝓝 ((q:ℝ)/2)) := by
  classical
  obtain ⟨C,hC,hav⟩ := Orders.eventually_available 1
  let x (n : ℕ) := √(n:ℝ)
  have hx : Tendsto x atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let L (n : ℕ) := (q:ℝ)/2*(1-TourLimit.err C (x n))*Real.exp (-(2*(TourLimit.err C (x n)*Real.log (q*x n))))
  have hE := (TourLimit.err_tendsto C).comp hx
  have hLE := (TourLimit.err_log_tendsto C (by exact_mod_cast hq : 0 < (q:ℝ))).comp hx
  have hL : Tendsto L atTop (𝓝 ((q:ℝ)/2)) := by
    have hh := ((tendsto_const_nhds (x := (q:ℝ)/2)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hE)).mul
        (Real.continuous_exp.tendsto _ |>.comp ((hLE.const_mul 2).neg))
    simpa only [L,Function.comp_def,mul_zero,neg_zero,Real.exp_zero,sub_zero,mul_one] using hh
  let W (n : ℕ) (g : MassGame n) := g.Valid q ∧ L n ≤ g.mass^(1/(n:ℝ))/√(n:ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, ∃ g, W n g := by
    filter_upwards [TourLimit.tendsto_room.eventually hav,eventually_ge_atTop 256,hE.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hgot hn he
    obtain ⟨r,har,hrle,hgap⟩ := hgot
    obtain ⟨_,hfit,_,_⟩ := TourLimit.room_bounds (show 16 ≤ n by omega)
    have ⟨hl,hg⟩ := TourLimit.relative_gap hC hn hrle hgap
    change TourLimit.err C (x n)<1/2 at he
    change (x n)-(r:ℝ) ≥ 0 at hl
    change (x n-r+2)/x n ≤ TourLimit.err C (x n) at hg
    have hx16 : 16 ≤ x n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hx0 : 0 < x n := by linarith
    have hr : 4 ≤ r := by
      have hh := (div_le_iff₀ hx0).mp hg
      have hh' := mul_lt_mul_of_pos_right he hx0
      exact_mod_cast (by linarith : 4 ≤ (r:ℝ))
    have hfit' := (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hrle 2) hrle) 3).trans hfit
    obtain ⟨g,hvalid,hamp⟩ := exists_tour_mass_game hr har hq hfit'
    exact ⟨g,hvalid,TourLimit.scalar_root_lower (by omega) hr hq (by linarith) hg hamp⟩
  let g (n : ℕ) := if h : ∃ z, W n z then Classical.choose h else default
  have hg : ∀ᶠ n : ℕ in atTop, W n (g n) := hev.mono fun n h => by simpa [g,h] using Classical.choose_spec h
  refine ⟨g,hg.mono (fun _ h => h.1),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL (simultaneous_patience_limit hq).1 (hg.mono (fun _ h => h.2))
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with n h hn
  let _ : NeZero n := ⟨by omega⟩
  have hh := gameRankCost_le_U h.1.grid h.1.uniqueFull 1
  rw [h.1.rankCost_eq] at hh
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow h.1.mass_pos.le hh (by positivity)) (Real.sqrt_nonneg _)

/-- Equation (mid) of the source, with exp(o(n)) made explicit by an error
sequence e with e(n)/n→0. The displayed mass is the attained minimum of
each side, and equals the signed displacement 2v-q. -/
public theorem simultaneous_patience_midpoint {q : ℕ} (hq : 0<q) :
    ∃ (g : (n : ℕ) → MassGame n) (e : ℕ → ℝ),
      Tendsto (fun n : ℕ => e n/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, (g n).Valid q ∧
        IsLeast (range (g n).row) (2*(g n).value-q) ∧ IsLeast (range (g n).col) (2*(g n).value-q) ∧
        2*(g n).value-q = (2/((q:ℝ)*√(n:ℝ)))^n*Real.exp (e n) := by
  obtain ⟨g,hg,ht⟩ := exists_mass_game_sequence hq
  let e (n : ℕ) := -Real.log (g n).mass - (n:ℝ)*Real.log (2/((q:ℝ)*√(n:ℝ)))
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hq2 : 0<(q:ℝ)/2 := by positivity
  have hlog := (Real.continuousAt_log hq2.ne').tendsto.comp ht
  refine ⟨g,e,?_,?_⟩
  · have hh := (tendsto_const_nhds (x := Real.log ((q:ℝ)/2))).sub hlog
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with n h hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hs := Real.sqrt_pos.mpr hn0
    change Real.log ((q:ℝ)/2) - Real.log ((g n).mass^(1/(n:ℝ))/√(n:ℝ)) = e n/(n:ℝ)
    simp only [e,Real.log_div hq0.ne' (by norm_num : (2:ℝ)≠0),
      Real.log_div (Real.rpow_pos_of_pos h.mass_pos _).ne' hs.ne',Real.log_rpow h.mass_pos,
      Real.log_div (by norm_num : (2:ℝ)≠0) (mul_pos hq0 hs).ne', Real.log_mul hq0.ne' hs.ne']
    field_simp; ring
  · filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with n h hn
    refine ⟨h,h.midpoint ▸ h.row_min,h.midpoint ▸ h.col_min,?_⟩
    rw [← h.midpoint]
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hp : 0<2/((q:ℝ)*√(n:ℝ)) := by positivity
    simp only [e,Real.exp_sub,Real.exp_neg, Real.exp_log h.mass_pos, ← Real.log_pow, Real.exp_log (pow_pos hp n)]
    field_simp
end
end Patience
