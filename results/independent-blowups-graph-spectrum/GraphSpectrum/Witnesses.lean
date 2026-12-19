module

public import GraphSpectrum.Ratio
public import GraphSpectrum.Witnesses.Loss
public import GraphSpectrum.Amplification
public import GraphSpectrum.Cycles

@[expose] public section

/-!
# Explicit outer and inner graphs

Apply the strict finite estimate to a certified optimal packing. The
result uses an attained spectral maximum, not an approximation to it.
The same point witnessing strictness at the smaller size also witnesses
a strict doubling and unbounded amplification (Proposition 6.1).
-/

namespace GraphSpectrum

private theorem pentagon_nonempty : Nonempty (Graph.cycle 5).V := ⟨(0 : Fin 5)⟩

theorem pentagon_ratio :
    IsLUB (innerRatios (Graph.cycle 5) (Graph.cycle 5)) (Real.sqrt 5 / 2) := by
  have h := (ratio _ _ pentagon_nonempty pentagon_nonempty).2.1
  rwa [pentagon_packing,pentagon_capacity,pentagon_quotient] at h

theorem strict_of_loss {G : Graph} (hG : Nonempty G.V)
    {w : G.V → ℝ} (hw : G.Feasible w) (he : G.mass w = G.kappa)
    {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    (hl : loss (G.localMass w) G.degreeMax m p < G.kappa / G.capacity) :
    ∃ f ∈ spectrum, f (G.blowup m) < (m : ℝ) * f G := by
  have hL := loss_positive
    (localMass_pos hw (show 0 < G.mass w by rw [he]; exact packing_spectral.pos hG))
    G.degreeMax m p
  have hT := Graph.capacity_pos hG
  have hr : 1 < maxRatio G G m := by
    apply lt_of_lt_of_le _ (finite_ratio G G hG hG w hw he hm hp).1
    rw [one_lt_div (mul_pos hT hL),mul_comm]
    exact (lt_div_iff₀ hT).mp hl
  obtain ⟨f,hf,hval⟩ := (maxRatio_attained hG hG hm).1
  have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  exact ⟨f,hf,(one_lt_div ((show IsSpectral f from hf).pos hB)).mp (hr.trans_eq hval.symm)⟩

private theorem strict_pentagon {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    (hl : loss (3/2) 2 m p < Real.sqrt 5 / 2) :
    ∃ f ∈ spectrum, f ((Graph.cycle 5).blowup m) < m * f (Graph.cycle 5) := by
  obtain ⟨hw,hmass,hlocal,hd⟩ := pentagon_weights
  apply strict_of_loss pentagon_nonempty hw (hmass.trans pentagon_packing.symm) hm hp
  rwa [hlocal,hd,pentagon_packing,pentagon_capacity,pentagon_quotient]

theorem pentagon_witnesses : ∀ m : ℕ, m = 2^24 ∨ m = 2^22 →
    ∃ f ∈ spectrum, f ((Graph.cycle 5).blowup m) < m * f (Graph.cycle 5) := by
  rintro m (rfl | rfl)
  · exact strict_pentagon (by positivity) (by norm_num : (1:ℝ) < 5/4) loss24
  · exact strict_pentagon (by positivity) (by norm_num : (1:ℝ) < 4/3) loss22

theorem strict_doubling : ∃ f ∈ spectrum,
    f ((Graph.cycle 5).blowup (2^22)) < ((2^22 : ℕ) : ℝ) * f (Graph.cycle 5) ∧
    ∃ i : ℕ, i < 22 ∧ f (((Graph.cycle 5).blowup (2^i)).blowup 2) <
      2 * f ((Graph.cycle 5).blowup (2^i)) := by
  obtain ⟨f,hf,h⟩ := pentagon_witnesses (2^22) (.inr rfl)
  exact ⟨f,hf,h,strict_doubling_of hf h⟩

theorem amplification : ∃ f ∈ spectrum, ∀ M : ℝ, ∃ (G : Graph) (m : ℕ),
    Nonempty G.V ∧ 0 < m ∧ M < f G * f (Graph.edgeless m) / f (G.blowup m) := by
  obtain ⟨f,hf,h⟩ := pentagon_witnesses (2^22) (.inr rfl)
  exact ⟨f,hf,amplification_of pentagon_nonempty hf (by positivity : 0 < (2:ℕ)^22) h⟩

end GraphSpectrum
