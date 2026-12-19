module

public import GraphSpectrum.Ratio.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Sharp ratios and the equality criterion

In Theorem 1.1 the two limiting parameters in the finite estimate are
not exchanged. For a strict lower test choose p near 1, then choose a
tail of tag sizes for that one p. The extremizers may vary arbitrarily.
-/

open Filter Topology
namespace GraphSpectrum

private theorem loss_limit (D : ℝ) (d : ℕ) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun m : ℕ => loss D d m p) atTop (𝓝 (D ^ (1 - 1 / p))) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun m : ℕ => 1 + (d : ℝ) * (m : ℝ) ^ (1 - p)) atTop (𝓝 1) := by
    simpa using (ht.const_mul (d : ℝ)).const_add (1 : ℝ)
  simpa only [Real.one_rpow,mul_one,loss] using
    (hs.rpow_const (p := 1 / p) (.inl one_ne_zero)).const_mul (D ^ (1 - 1 / p))

private theorem lower_limit {D K T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    Tendsto (fun p : ℝ => K / (T * D ^ (1 - 1 / p))) (𝓝[>] 1) (𝓝 (K/T)) := by
  have he : Tendsto (fun p : ℝ => 1 - 1 / p) (𝓝[>] 1) (𝓝 0) := by
    have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hi one_ne_zero)
  have hw : Tendsto (fun p : ℝ => D ^ (1 - 1 / p)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := D)).rpow he (.inl hD.ne')
  simpa only [mul_one,Pi.div_def] using
    (tendsto_const_nhds (x := K)).div (hw.const_mul T) (mul_pos hT zero_lt_one).ne'

theorem maxRatio_limit {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V) :
    Tendsto (maxRatio F G) atTop (𝓝 (F.kappa / G.capacity)) := by
  obtain ⟨w,hw,he⟩ := F.optimal
  have hD := localMass_pos hw (show 0 < F.mass w by rw [he]; exact packing_spectral.pos hF)
  have hT := Graph.capacity_pos hG
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have ha := (lower_limit (K := F.kappa) hD hT).eventually_const_lt hr
    have hgt : ∀ᶠ p : ℝ in 𝓝[>] 1, 1 < p := self_mem_nhdsWithin
    obtain ⟨p,hp,hpr⟩ := (hgt.and ha).exists
    have hl : Tendsto
        (fun m : ℕ => F.kappa / (G.capacity * loss (F.localMass w) G.degreeMax m p))
        atTop (𝓝 (F.kappa / (G.capacity * (F.localMass w) ^ (1 - 1 / p)))) :=
      tendsto_const_nhds.div ((loss_limit _ _ hp).const_mul _) (mul_pos hT
        (Real.rpow_pos_of_pos hD _)).ne'
    filter_upwards [hl.eventually_const_lt hpr,eventually_gt_atTop (0 : ℕ)] with m hmr hm
    exact hmr.trans_le (finite_ratio F G hF hG w hw he hm hp).1
  · intro r hr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact (maxRatio_upper hF hG hm).trans_lt hr

/-- Theorem 1.1. Both extremal expressions refer to the same spectrum. -/
theorem ratio (F G : Graph) (hF : Nonempty F.V) (hG : Nonempty G.V) :
    Tendsto (maxRatio F G) atTop (𝓝 (F.kappa / G.capacity)) ∧
    IsLUB (innerRatios F G) (F.kappa / G.capacity) ∧
    ∀ m, 0 < m → IsGreatest (blowupRatios F G m) (maxRatio F G m) := by
  have hlim := maxRatio_limit hF hG
  refine ⟨hlim,⟨?_,?_⟩,fun _ hm => maxRatio_attained hF hG hm⟩
  · rintro _ ⟨f,hf,H,hH,rfl⟩
    exact inner_bound hG hH hf
  · intro r hr
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact hr (maxRatio_mem hF hG hm)

/-- Any choice of maximizer for each positive m has the same two limits. -/
theorem maximizers {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    (f : ℕ → Graph → ℝ)
    (hf : ∀ m : ℕ, 0 < m → f m ∈ spectrum ∧
      (m : ℝ) * f m F / f m (G.blowup m) = maxRatio F G m) :
    Tendsto (fun m => f m F) atTop (𝓝 F.kappa) ∧
    Tendsto (fun m => f m (G.blowup m) / m) atTop (𝓝 G.capacity) := by
  have hT := Graph.capacity_pos hG
  have hk := packing_spectral.pos hF
  have hr := maxRatio_limit hF hG
  have hl : Tendsto (fun m => maxRatio F G m * G.capacity) atTop (𝓝 F.kappa) := by
    simpa only [div_mul_cancel₀ _ hT.ne'] using hr.mul_const G.capacity
  have hu : Tendsto (fun m => f m F) atTop (𝓝 F.kappa) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      obtain ⟨hs,he⟩ := hf m hm
      have hsf : IsSpectral (f m) := hs
      have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
      have hb := (spectral_sandwich hsf G (Graph.edgeless m)).1
      rw [hsf.edgeless] at hb
      rw [← he,div_mul_eq_mul_div,div_le_iff₀ (hsf.pos hB),mul_comm _ (f m F),mul_assoc,mul_comm (m : ℝ)]
      exact mul_le_mul_of_nonneg_left hb (hsf.nonneg F)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      exact spectral_le_packing (hf m hm).1 _
  refine ⟨hu,?_⟩
  have h := hu.div hr (div_pos hk hT).ne'
  rw [div_div_cancel₀ hk.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  obtain ⟨hs,he⟩ := hf m hm
  have hp := (show IsSpectral (f m) from hs).pos hF
  change f m F / maxRatio F G m = _
  rw [← he,div_div_eq_mul_div,mul_comm (m : ℝ),mul_div_mul_left _ _ hp.ne']

/-- The first clause of Corollary 1.2, allowing even an empty inner graph. -/
theorem criterion (G : Graph) (hG : Nonempty G.V) :
    (∀ f ∈ spectrum, ∀ H : Graph, f (G.lex H) = f G * f H) ↔ G.capacity = G.kappa := by
  constructor
  · intro all
    have hupper : G.kappa / G.capacity ≤ 1 := by
      apply (ratio G G hG hG).2.1.2
      rintro _ ⟨f,hf,H,hH,rfl⟩
      have fs : IsSpectral f := hf
      rw [all f hf H,div_self (mul_pos (fs.pos hG) (fs.pos hH)).ne']
    rw [div_le_iff₀ (Graph.capacity_pos hG),one_mul] at hupper
    exact (packing_spectral.capacity_le G).antisymm hupper
  · intro he f hf H
    have fs : IsSpectral f := hf
    have eq : G.capacity = f G := (fs.capacity_le G).antisymm
      ((spectral_le_packing fs G).trans_eq he.symm)
    have h := spectral_sandwich fs G H
    rw [eq] at h
    exact h.2.antisymm h.1

end GraphSpectrum
