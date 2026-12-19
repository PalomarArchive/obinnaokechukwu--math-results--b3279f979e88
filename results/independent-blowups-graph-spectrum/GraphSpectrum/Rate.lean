module

public import GraphSpectrum.Rate.Fixed
public import GraphSpectrum.Rate.Maximum
public import GraphSpectrum.Rate.Simulation
public import GraphSpectrum.Ratio

@[expose] public section

/-!
# Simulation rates for tagged graphs

Theorem 1.5 and Proposition 7.2. In each family, the limiting ratio is
at least one, so the lower cutoff in Proposition 7.1 disappears at the
limit. The reverse comparison in Theorem 1.5 works block by block.
-/

open Filter Topology

namespace GraphSpectrum

private theorem tendsto_rate_of_rho {G : Graph} (hG : Nonempty G.V) {X Y : ℕ → Graph}
    (hne : ∀ n, 0 < n → Nonempty (X n).V ∧ Nonempty (Y n).V)
    (hr : Tendsto (fun n => rho (X n) (Y n)) atTop (𝓝 (G.kappa / G.capacity))) :
    Tendsto (fun n => rate (X n) (Y n)) atTop (𝓝 (Real.logb 2 (G.kappa / G.capacity))) := by
  have hq : 1 ≤ G.kappa / G.capacity :=
    (one_le_div (Graph.capacity_pos hG)).2 (packing_spectral.capacity_le G)
  have hm := (tendsto_const_nhds (x := (1 : ℝ))).max hr
  rw [max_eq_right hq] at hm
  apply (hm.logb (b := 2) (zero_lt_one.trans_le hq).ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨hx, hy⟩ := hne n hn
  exact (simulation_rate hx hy).2.2.symm

private theorem blowup_rate_of_ratio {G : Graph} (hG : Nonempty G.V)
    (hr : Tendsto (maxRatio G G) atTop (𝓝 (G.kappa / G.capacity))) :
    Tendsto (fun m => rate (G.copies m) (G.blowup m)) atTop
      (𝓝 (Real.logb 2 (G.kappa / G.capacity))) := by
  refine tendsto_rate_of_rho hG (X := G.copies) (Y := G.blowup) ?_ ?_
  · intro m hm
    exact ⟨⟨(⟨0, hm⟩, hG.some)⟩, ⟨(hG.some, ⟨0, hm⟩)⟩⟩
  · apply hr.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hB : Nonempty (G.blowup m).V := ⟨(hG.some, ⟨0, hm⟩)⟩
    rw [maxRatio_eq_rho hG hG hm, rho_copies hG hB m]

/-- Theorem 1.5. In reverse, one side label suffices at every positive block length. -/
theorem blowup_rate {G : Graph} (hG : Nonempty G.V) :
    Tendsto (fun m => rate (G.copies m) (G.blowup m)) atTop
      (𝓝 (Real.logb 2 (G.kappa / G.capacity))) ∧
    ∀ m n, 0 < m → 0 < n → sideCount (G.blowup m) (G.copies m) n = 1 := by
  refine ⟨blowup_rate_of_ratio hG (maxRatio_limit hG hG), ?_⟩
  intro m n _ _
  have h : 1 ∈ admissibleCounts (G.blowup m) (G.copies m) n :=
    ⟨Nat.one_pos, ((G.blowup_le_copies m).power_mono n).trans (Graph.copies_one _).2⟩
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem ⟨1, h⟩).1

/-- Proposition 7.2. Take the spectral maximum separately for each tag count. -/
theorem pointwise_limits {G : Graph} (hG : Nonempty G.V) :
    (∀ f ∈ spectrum, Tendsto (fun l => f (pointwiseSource G l) / f (pointwiseTarget G l))
      atTop (𝓝 1)) ∧
    Tendsto (fun l => rho (pointwiseSource G l) (pointwiseTarget G l)) atTop
      (𝓝 (G.kappa / G.capacity)) ∧
    Tendsto (fun l => rate (pointwiseSource G l) (pointwiseTarget G l)) atTop
      (𝓝 (Real.logb 2 (G.kappa / G.capacity))) := by
  have hr := pointwise_maximum hG
  refine ⟨pointwise_fixed hG, hr, tendsto_rate_of_rho hG
    (X := pointwiseSource G) (Y := pointwiseTarget G) ?_ hr⟩
  intro l hl
  have htwo : 0 < (2 : ℕ) ^ l := pow_pos (by decide) l
  exact ⟨⟨(⟨0, htwo⟩, hG.some, ⟨0, hl⟩)⟩, ⟨(hG.some, ⟨0, Nat.mul_pos hl htwo⟩)⟩⟩

/-- Proposition 7.2, including the strict gap for every fixed nonempty finite list. -/
theorem pointwise {G : Graph} (hG : Nonempty G.V) :
    (∀ f ∈ spectrum, Tendsto (fun l => f (pointwiseSource G l) / f (pointwiseTarget G l))
      atTop (𝓝 1)) ∧
    Tendsto (fun l => rho (pointwiseSource G l) (pointwiseTarget G l)) atTop
      (𝓝 (G.kappa / G.capacity)) ∧
    Tendsto (fun l => rate (pointwiseSource G l) (pointwiseTarget G l)) atTop
      (𝓝 (Real.logb 2 (G.kappa / G.capacity))) ∧
    (G.capacity < G.kappa →
      0 < Real.logb 2 (G.kappa / G.capacity) ∧
      ∀ S : Finset (Graph → ℝ), S.Nonempty → (∀ f ∈ S, f ∈ spectrum) →
        Tendsto (fun l => sSup ((fun f : Graph → ℝ =>
          Real.logb 2 (max 1 (f (pointwiseSource G l) / f (pointwiseTarget G l)))) '' (S : Set _)))
          atTop (𝓝 0)) := by
  obtain ⟨hf, hr, he⟩ := pointwise_limits hG
  refine ⟨hf, hr, he, fun hgap => ⟨?_, pointwise_finite hG⟩⟩
  exact Real.logb_pos one_lt_two ((one_lt_div (Graph.capacity_pos hG)).2 hgap)

end GraphSpectrum
