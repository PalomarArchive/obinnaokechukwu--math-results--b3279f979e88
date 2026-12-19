module

public import AdderBounds.Disjoint

@[expose] public section

/-! # Two disjoint image sets on a common base label and two score fibres -/

noncomputable section
open Finset
namespace AdderBounds.Graph.Config
variable {A E V : Type} [DecidableEq A] [Fintype E] [DecidableEq E] [DecidableEq V]
  (g h : E → Edge V) (U W : Finset A)
abbrev Twin :=
  Σ x : E → A, ↥(imageSet g (mask U x)) × ↥(imageSet h (mask W x))
variable [Fintype A] [Nonempty A]
theorem twin_size (hd : Disjoint U W) (hp : fraction W = fraction U) :
    pairWeight g h (fraction U) ≤ (Fintype.card (Twin g h U W) : ℝ) /
      Fintype.card A ^ Fintype.card E := by
  simpa [Twin,Fintype.card_sigma,avg,pairWeight] using expected_disjoint g h U W hd hp

variable {L d K : ℕ}

private theorem bit_score {b : ℕ} (hb : central d ^ (2*L) ≤ (b:ℝ) / 2^(L*d)) :
    0 < b ∧ 2*L*Real.logb 2 (central d) + ((L*d:ℕ):ℝ)*bit 2 ≤ bit b := by
  have hc := central_pos d
  have hu := (le_div_iff₀ (by positivity)).mp hb
  have pb := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hu)
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,Real.logb_pow,
    Nat.cast_mul 2 L, Nat.cast_ofNat] at h₂
  exact ⟨pb,by simpa only [bit,Nat.cast_ofNat] using h₂⟩

private theorem twin_log {n a b c : ℕ} {p : ℝ} (hn : 0 < n) (hd : 2 ≤ d) (hK : 2 ≤ K)
    (hL : K ≤ L) (hm : 4*K ≤ L*d) (hp : 0 < p) (hp' : p ≤ 1)
    (ha : (p^(2*K-1)*Z L d K)^2 * avoid (L*d) (2*K) ≤ (a:ℝ)/(n:ℝ)^(L*d))
    (hb : central d ^ (2*L) ≤ (b:ℝ)/2^(L*d))
    (hc : central d ^ (2*L) ≤ (c:ℝ)/2^(L*d)) :
    0 < a*b*c ∧ ((L*d:ℕ):ℝ) * bit (n * 4) + 2*single L d K p (central d) +
      overlap (L*d) (2*K) ≤ bit (a*b*c) := by
  obtain ⟨pb,hb'⟩ := bit_score hb
  obtain ⟨pc,hc'⟩ := bit_score hc
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hz := Z_pos hd hK hL
  obtain ⟨h₀,h₃⟩ := avoid_log (by omega : 2*(2*K) ≤ L*d)
  have ht := (le_div_iff₀ (by positivity)).mp ha
  have pa := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ht
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) h₀.ne',
    Real.logb_pow,Real.logb_pow,Nat.cast_ofNat] at h₁
  refine ⟨Nat.mul_pos (Nat.mul_pos pa pb) pc,?_⟩
  have h₄ : bit 4 = bit 2 + bit 2 := bit_mul (by decide : 0 < 2) (by decide : 0 < 2)
  rw [bit_mul (Nat.mul_pos pa pb) pc, bit_mul pa pb, bit_mul hn (by decide),h₄,single]
  have hf := forest_log hd hK hL hp hp'
  unfold bit at *
  linarith only [h₁,hb',hc',hf,h₃]

theorem twin_gain {L d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L)
    (hm : 4*K ≤ L*d) (hu : Disjoint U W) (hp : 0 < fraction U) (hw : fraction W = fraction U) :
    ∃ (g h : Ends L d → Edge (Fin L ⊕ Fin L)) (z s : Fin L ⊕ Fin L → ℤ),
      let n := Fintype.card (Twin g h U W) * (scores g z).card * (scores h s).card
      0 < n ∧ ((L*d:ℕ):ℝ)*bit (Fintype.card A * 4) +
        2*single L d K (fraction U) (central d) + overlap (L*d) (2*K) ≤ bit n := by
  obtain ⟨g,h,hg,hh,hp'⟩ := pair_high hd hK hL hm hp.le
  obtain ⟨z,hz⟩ := score_bound g d hg
  obtain ⟨s,hs⟩ := score_bound h d hh
  have ha := hp'.trans (twin_size g h U W hu hw)
  have he : Fintype.card (Ends L d) = L*d := by simp [Ends]
  rw [he] at ha hz hs
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hz hs
  exact ⟨g,h,z,s,twin_log Fintype.card_pos hd hK hL hm hp (fraction_le _) ha hz hs⟩
end AdderBounds.Graph.Config
