module

public import GraphSpectrum.Packing.Local
public import GraphSpectrum.Ratio.Finite
public import GraphSpectrum.Rate.Loss

@[expose] public section

/-!
# The spectral maximum in Proposition 7.2

The source of the finite ratio bound varies with the index. Bounding its local
mass by the total packing mass gives a loss depending only on the base graph
and the index.
-/

open Filter Topology
namespace GraphSpectrum

/-- Replicating the source scales its attained spectral ratio by the number of copies. -/
theorem rho_copies {F Y : Graph} (hF : Nonempty F.V) (hY : Nonempty Y.V) (k : ℕ) :
    rho (F.copies k) Y = (k : ℝ) * rho F Y := by
  obtain ⟨⟨f, hf, he⟩, hb⟩ := rho_isGreatest hF hY
  apply IsGreatest.csSup_eq
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · change f (F.copies k) / f Y = _
    rw [(show IsSpectral f from hf).copies, mul_div_assoc]
    exact congrArg ((k : ℝ) * ·) he
  · rintro _ ⟨g, hg, rfl⟩
    change g (F.copies k) / g Y ≤ _
    rw [(show IsSpectral g from hg).copies, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb ⟨g, hg, rfl⟩) (Nat.cast_nonneg _)

private theorem pointwise_loss_le {D K p : ℝ} (hD : 0 < D) (hDK : D ≤ K) (hp : 1 < p)
    (d m : ℕ) : loss D d m p ≤ loss K d m p := by
  have he : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hp.le)
  unfold loss
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD.le hDK he) (by positivity)

private theorem pointwise_bounds {G : Graph} (hG : Nonempty G.V) {l : ℕ} (hl : 0 < l) :
    G.kappa / (G.capacity *
      loss ((l : ℝ) * G.kappa) G.degreeMax (l * 2 ^ l) (1 + 1 / Real.sqrt l)) ≤
        rho (pointwiseSource G l) (pointwiseTarget G l) ∧
    rho (pointwiseSource G l) (pointwiseTarget G l) ≤ G.kappa / G.capacity := by
  have hF : Nonempty (G.blowup l).V := ⟨(hG.some, ⟨0, hl⟩)⟩
  have hm : 0 < l * 2 ^ l := by positivity
  have hY : Nonempty (pointwiseTarget G l).V := ⟨(hG.some, ⟨0, hm⟩)⟩
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hp : 1 < 1 + 1 / Real.sqrt l :=
    lt_add_of_pos_right _ (one_div_pos.mpr (Real.sqrt_pos_of_pos hl'))
  obtain ⟨w, hw, he⟩ := (G.blowup l).optimal
  obtain ⟨hD, hDK⟩ := localMass_bounds hF hw he
  have hD' := zero_lt_one.trans_le hD
  rw [packing_blowup] at hDK
  have hle := pointwise_loss_le hD' hDK hp G.degreeMax (l * 2 ^ l)
  have hid : maxRatio (G.blowup l) G (l * 2 ^ l) =
      l * rho (pointwiseSource G l) (pointwiseTarget G l) := by
    rw [maxRatio_eq_rho hF hG hm, Nat.cast_mul, mul_assoc, pointwiseSource, rho_copies hF hY]
    rfl
  obtain ⟨hlo, hhi⟩ := finite_ratio _ _ hF hG w hw he hm hp
  rw [packing_blowup, hid, mul_div_assoc] at hlo hhi
  refine ⟨?_, le_of_mul_le_mul_left hhi hl'⟩
  refine le_trans ?_ (le_of_mul_le_mul_left hlo hl')
  exact div_le_div_of_nonneg_left (packing_state.nonneg G)
    (mul_pos (Graph.capacity_pos hG) (loss_positive hD' _ _ _))
    (mul_le_mul_of_nonneg_left hle G.capacity_nonneg)

/-- Proposition 7.2, the limit of the maxima over the entire spectrum. -/
theorem pointwise_maximum {G : Graph} (hG : Nonempty G.V) :
    Tendsto (fun l => rho (pointwiseSource G l) (pointwiseTarget G l)) atTop
      (𝓝 (G.kappa / G.capacity)) := by
  let L (l : ℕ) := loss ((l : ℝ) * G.kappa) G.degreeMax (l * 2 ^ l) (1 + 1 / Real.sqrt l)
  have hL : Tendsto L atTop (𝓝 1) :=
    tendsto_pointwise_loss (packing_state.one_le hG) G.degreeMax
  have hlim : Tendsto (fun l => G.kappa / (G.capacity * L l)) atTop
      (𝓝 (G.kappa / G.capacity)) := by
    have h := (tendsto_const_nhds (x := G.kappa)).div
      (hL.const_mul G.capacity) (mul_ne_zero (Graph.capacity_pos hG).ne' one_ne_zero)
    rw [mul_one] at h
    exact h
  have hb := (eventually_gt_atTop (0 : ℕ)).mono fun _ hl => pointwise_bounds hG hl
  exact hlim.squeeze' tendsto_const_nhds (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end GraphSpectrum
