module

public import GraphSpectrum.Duality.Quotient
public import GraphSpectrum.Compact

@[expose] public section

/-!
# Sharp catalyst ratios

Appendix A and equation (catalyst). A separating spectral point exists at
each rational price strictly below the infimum. Maximize the ratio on the
compact spectrum, then use a strict intermediate price if there is a gap.
-/

namespace GraphSpectrum

theorem spectrum_nonempty : spectrum.Nonempty := by
  obtain ⟨f,hf,_⟩ := Duality.spectral_pullback (Duality.conservative Duality.laws)
  exact ⟨f,hf⟩

theorem card_mem_catalystRatios {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    (U.card : ℝ) ∈ catalystRatios U V := by
  let Z := Graph.edgeless 1
  have hz : Nonempty Z.V := ⟨⟨0, Nat.one_pos⟩⟩
  refine ⟨U.card, 1, Z, Fintype.card_pos_iff.2 hU, Nat.one_pos, hz, ?_, by simp⟩
  have hu := ((U.strong Z).copies_one.1.trans U.strong_one.1).trans U.le_edgeless
  have hv := (Graph.one_le hV).trans V.strong_one.2
  exact hu.trans <| (Graph.edgeless U.card).strong_one.2.trans (hv.copies_mono U.card)

theorem catalystRatios_nonempty {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    (catalystRatios U V).Nonempty := ⟨_, card_mem_catalystRatios hU hV⟩

theorem IsSpectral.ratio_le_tau {U V : Graph} {f : Graph → ℝ} (hf : IsSpectral f)
    (hU : Nonempty U.V) (hV : Nonempty V.V) :
    f U / f V ≤ sInf (catalystRatios U V) := by
  apply le_csInf (catalystRatios_nonempty hU hV)
  rintro _ ⟨a,b,Z,_,hb,hZ,hc,rfl⟩
  have hp := hf.mono hc
  rw [hf.copies, hf.copies, hf.mul, hf.mul, ← mul_assoc, ← mul_assoc] at hp
  apply (div_le_div_iff₀ (hf.pos hV) (by exact_mod_cast hb : 0 < (b : ℝ))).2
  rw [mul_comm (f U)]
  exact (mul_le_mul_iff_left₀ (hf.pos hZ)).1 hp

theorem catalyst_bounds {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    1 / (V.card : ℝ) ≤ sInf (catalystRatios U V) ∧ sInf (catalystRatios U V) ≤ U.card := by
  obtain ⟨f,hf⟩ := spectrum_nonempty
  have hs : IsSpectral f := hf
  have hlow := hs.ratio_le_tau hU hV
  have hb : BddBelow (catalystRatios U V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a,b,Z,_,_,_,_,rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨le_trans ?_ hlow, csInf_le hb (card_mem_catalystRatios hU hV)⟩
  exact (one_div_le_one_div_of_le (hs.pos hV) (hs.le_card V)).trans
    (div_le_div_of_nonneg_right (hs.one_le hU) (hs.nonneg V))

private theorem intermediate_price {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  have hxy := sub_pos.2 h
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (y - x))
  have hb' := (one_div_pos.2 hxy).trans hb
  refine ⟨⌊x*b⌋₊ + 1,b,Nat.succ_pos _,by exact_mod_cast hb',?_,?_⟩
  · rw [lt_div_iff₀ hb', Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ hb', Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg hx hb'.le), (div_lt_iff₀ hxy).1 hb]

/-- Equation (catalyst), including attainment on the full spectrum. -/
theorem catalyst_duality {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    IsGreatest ((fun f : Graph → ℝ => f U / f V) '' spectrum) (sInf (catalystRatios U V)) := by
  have coord (X : Graph) : ContinuousOn (fun f : Graph → ℝ => f X) spectrum :=
    (continuous_apply X).continuousOn
  have hc : ContinuousOn (fun f : Graph → ℝ => f U / f V) spectrum :=
    (coord U).div (coord V) (fun f hf => ((show IsSpectral f from hf).pos hV).ne')
  obtain ⟨f,hf,hm⟩ := spectrum_compact.exists_isMaxOn spectrum_nonempty hc
  have fs : IsSpectral f := hf
  have h : sInf (catalystRatios U V) ≤ f U / f V := by
    by_contra! hlt
    obtain ⟨a,b,ha,hb,hg,hl⟩ :=
      intermediate_price (div_nonneg (fs.nonneg U) (fs.nonneg V)) hlt
    obtain ⟨g,hg',hprice⟩ := Duality.below_tau hV ha hb hl
    have gs : IsSpectral g := hg'
    apply hg.not_ge
    refine le_trans ?_ (hm hg')
    apply (div_le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ)) (gs.pos hV)).2
    have hp := hprice (Graph.edgeless 1)
    rw [gs.mul, gs.mul, gs.unit, mul_one, mul_one, mul_comm (b : ℝ)] at hp
    exact hp
  refine ⟨⟨f,hf,le_antisymm (fs.ratio_le_tau hU hV) h⟩, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (show IsSpectral g from hg).ratio_le_tau hU hV

theorem rho_eq_sInf {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    rho U V = sInf (catalystRatios U V) :=
  (catalyst_duality hU hV).csSup_eq

theorem rho_isGreatest {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    IsGreatest ((fun f : Graph → ℝ => f U / f V) '' spectrum) (rho U V) := by
  rw [rho_eq_sInf hU hV]
  exact catalyst_duality hU hV

end GraphSpectrum
