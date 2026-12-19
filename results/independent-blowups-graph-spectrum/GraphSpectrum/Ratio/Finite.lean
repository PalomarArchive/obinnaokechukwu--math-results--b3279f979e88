module

public import GraphSpectrum.Counts
public import GraphSpectrum.Duality.Catalyst
public import GraphSpectrum.Packing
public import GraphSpectrum.Parameters
public import GraphSpectrum.Sampling

@[expose] public section

/-!
# The finite blow-up ratio

For every fixed comparison a single catalyst, of any size, works at
every length. A violation of the lower bound would force some power of
a number greater than one to exceed that same size (Proposition 5.2).
-/
namespace GraphSpectrum

private theorem tagged_max {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {m : ℕ} (hm : 0 < m) :
    IsGreatest (blowupRatios F G m) ((m : ℝ) * rho F (G.blowup m)) := by
  have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  obtain ⟨⟨f,hf,he⟩,hb⟩ := rho_isGreatest hF hB
  refine ⟨⟨f,hf,?_⟩,?_⟩
  · change (m : ℝ) * f F / f (G.blowup m) = _
    rw [mul_div_assoc]
    exact congrArg ((m : ℝ) * ·) he
  · rintro _ ⟨g,hg,rfl⟩
    change (m : ℝ) * g F / g (G.blowup m) ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb ⟨g,hg,rfl⟩) (Nat.cast_nonneg m)

theorem maxRatio_eq_rho {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {m : ℕ} (hm : 0 < m) :
    maxRatio F G m = (m : ℝ) * rho F (G.blowup m) :=
  (tagged_max hF hG hm).csSup_eq

theorem maxRatio_attained {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {m : ℕ} (hm : 0 < m) : IsGreatest (blowupRatios F G m) (maxRatio F G m) := by
  rw [maxRatio_eq_rho hF hG hm]
  exact tagged_max hF hG hm

theorem inner_bound {F G H : Graph} (hG : Nonempty G.V) (hH : Nonempty H.V)
    {f : Graph → ℝ} (hf : IsSpectral f) : f F * f H / f (G.lex H) ≤ F.kappa / G.capacity := by
  have hGH : Nonempty (G.lex H).V := ⟨(hG.some,hH.some)⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (spectral_le_packing hf F) G.capacity_nonneg)
  rw [div_le_div_iff₀ (hf.pos hGH) (Graph.capacity_pos hG),mul_assoc,mul_comm (f H)]
  exact mul_le_mul_of_nonneg_left (spectral_sandwich hf G H).1 (hf.nonneg F)

theorem maxRatio_mem {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {m : ℕ} (hm : 0 < m) : maxRatio F G m ∈ innerRatios F G := by
  obtain ⟨f,hf,he⟩ := (maxRatio_attained hF hG hm).1
  refine ⟨f,hf,Graph.edgeless m,⟨⟨0,hm⟩⟩,?_⟩
  rw [(show IsSpectral f from hf).edgeless,mul_comm]
  exact he.symm

theorem maxRatio_upper {F G : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {m : ℕ} (hm : 0 < m) : maxRatio F G m ≤ F.kappa / G.capacity := by
  obtain ⟨f,hf,H,hH,he⟩ := maxRatio_mem hF hG hm
  rw [he]
  exact inner_bound hG hH hf

theorem loss_positive {D : ℝ} (hD : 0 < D) (d m : ℕ) (p : ℝ) : 0 < loss D d m p :=
  mul_pos (Real.rpow_pos_of_pos hD _) (Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) _)

private theorem price_bound {F G Z : Graph} (hF : Nonempty F.V) (hG : Nonempty G.V)
    {w : F.V → ℝ} (hw : F.Feasible w) (he : F.mass w = F.kappa)
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hZ : Nonempty Z.V)
    (hc : (F.strong Z).copies b ≼ ((G.blowup m).strong Z).copies a) :
    F.kappa / (G.capacity * loss (F.localMass w) G.degreeMax m p) / m ≤ (a : ℝ) / b := by
  have hw' : 0 < F.mass w := he.symm ▸ packing_spectral.pos hF
  have hL := loss_positive (localMass_pos hw hw') G.degreeMax m p
  have hGL := mul_pos (Graph.capacity_pos hG) hL
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hz : 0 < Z.card := Fintype.card_pos_iff.mpr hZ
  rw [div_right_comm,div_le_div_iff₀ hGL (by exact_mod_cast hb : (0 : ℝ) < b),mul_comm _ (b : ℝ)]
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Z.card : ℝ) ((one_lt_div (mul_pos ha' hGL)).mpr h)
  have hn' : 0 < n := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,pow_zero] at hn
    exact hn.not_ge (by exact_mod_cast (show 1 ≤ Z.card from hz))
  rw [div_pow,lt_div_iff₀ (pow_pos (mul_pos ha' hGL) n)] at hn
  obtain ⟨h₁,h₂,h₃⟩ := reuse hZ ha hb hc n hn'
  have hs := sampling F G hF hG w hw hw' (pow_pos hb n) (Nat.mul_pos hz (pow_pos ha n))
    hn' hm hp (h₁.trans (h₂.trans h₃))
  rw [he,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow] at hs
  apply hn.not_ge
  rw [mul_pow,mul_pow,mul_pow]
  refine hs.trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.alpha_power_le_capacity_pow n) (by positivity))
    (pow_pos hL n).le

/-- Proposition 5.2. The input weight is any optimizer, not a chosen canonical one. -/
theorem finite_ratio (F G : Graph) (hF : Nonempty F.V) (hG : Nonempty G.V) (w : F.V → ℝ)
    (hw : F.Feasible w) (hw' : F.mass w = F.kappa) {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 < p) :
    F.kappa / (G.capacity * loss (F.localMass w) G.degreeMax m p) ≤ maxRatio F G m ∧
    maxRatio F G m ≤ F.kappa / G.capacity := by
  refine ⟨?_,maxRatio_upper hF hG hm⟩
  have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  rw [maxRatio_eq_rho hF hG hm,rho_eq_sInf hF hB,mul_comm (m : ℝ),
    ← div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
  apply le_csInf (catalystRatios_nonempty hF hB)
  rintro _ ⟨a,b,Z,ha,hb,hZ,hc,rfl⟩
  exact price_bound hF hG hw hw' hm hp ha hb hZ hc

end GraphSpectrum
