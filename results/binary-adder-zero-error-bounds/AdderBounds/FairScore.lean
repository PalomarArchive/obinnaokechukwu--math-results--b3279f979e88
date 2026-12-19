module

public import AdderBounds.RateTransfer

@[expose] public section

/-! # Pairing a flag book with a full one-bit score fibre
The estimate is in total bits, with all binomial losses retained.
-/
open Finset
noncomputable section
namespace AdderBounds.Graph.Config
variable {E V A : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

def scores (d : E → Edge V) (z : V → ℤ) :=
  univ.filter fun x : E → Bool => scoreImage d (bitZ ∘ x) = z

theorem score_bound (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    ∃ z, central k ^ Fintype.card V ≤ ((scores d z).card:ℝ) / 2^Fintype.card E := by
  obtain ⟨z,h⟩ := large_image d univ
  have he (x : E → Bool) : imageBits d univ x = scoreImage d (bitZ ∘ x) := by
    funext v
    simp [imageBits,scoreImage,bitZ,ite_mul]
  refine ⟨z,?_⟩
  simpa [retention, hr, fibreProb, avg, scores, he, sum_boole] using h

theorem central_pos (d : ℕ) : 0 < central d :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ _))) (by positivity)

variable {L d K : ℕ}
private theorem log_pair {n a b : ℕ} {p : ℝ} (hn : 0<n) (hd : 2 ≤ d) (hK : 2 ≤ K)
    (hL : K ≤ L) (hp : 0 < p) (hp' : p ≤ 1)
    (ha : p^(2*K-1) * Z L d K ≤ (a:ℝ)/(n:ℝ)^(L*d))
    (hb : central d ^ (2*L) ≤ (b:ℝ)/2^(L*d)) :
    0 < a*b ∧ ((L*d:ℕ):ℝ) * bit (n * 2) + single L d K p (central d) ≤ bit (a*b) := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hc := central_pos d
  have hz := Z_pos hd hK hL
  have ht := (le_div_iff₀ (by positivity)).mp ha
  have hu := (le_div_iff₀ (by positivity)).mp hb
  have pa := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  have pb := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hu)
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ht
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow 2 (n:ℝ)] at h₁
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,Real.logb_pow,
    Nat.cast_mul 2 L, Nat.cast_ofNat] at h₂
  refine ⟨Nat.mul_pos pa pb,?_⟩
  rw [bit_mul pa pb, bit_mul hn (by decide),single]
  have hf := forest_log hd hK hL hp hp'
  unfold bit at *
  rw [Nat.cast_ofNat]
  linarith only [h₁,h₂,hf]

variable [DecidableEq A] [Fintype A] [Nonempty A]

omit [DecidableEq A] in
theorem fraction_le (U : Finset A) : fraction U ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (Nat.cast_le.mpr (card_le_univ _))

theorem pair_gain (U : Finset A) (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L)
    (hp : 0 < fraction U) :
    ∃ (π : Equiv.Perm (Ends L d)) (z : Fin L ⊕ Fin L → ℤ),
      let count := Fintype.card (FlagBook (regular π) U) * (scores (regular π) z).card
      0 < count ∧ ((L*d:ℕ):ℝ) * bit (Fintype.card A * 2) +
        single L d K (fraction U) (central d) ≤ bit count := by
  obtain ⟨π,hπ⟩ := exists_regular hd hK hL hp.le
  obtain ⟨z,hz⟩ := score_bound (regular π) d (regular_degree π)
  have ha := hπ.trans (flag_size (regular π) U)
  have he : Fintype.card (Ends L d) = L*d := by simp [Ends]
  rw [he] at ha hz
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hz
  exact ⟨π,z,log_pair Fintype.card_pos hd hK hL hp (fraction_le _) ha hz⟩

end AdderBounds.Graph.Config
