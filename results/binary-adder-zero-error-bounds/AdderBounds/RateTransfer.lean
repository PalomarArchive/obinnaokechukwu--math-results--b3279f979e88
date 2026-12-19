module

public import AdderBounds.Gain
public import AdderBounds.Capacity

@[expose] public section

/-! # One-switch rates for actual Cartesian adder codes
Use a regular graph with the proved forest growth. The term single
is the total additional log product, before dividing by the length.
-/
noncomputable section
namespace AdderBounds.Graph.Config
def single (L d K : ℕ) (p q : ℝ) :=
  let D := (d-1)*K
  let M := L*d
  2*H L K + 2*K*(bit d + Real.logb 2 p) + 2*H D K - H M (2*K) - 2*K -
    6*bit (M+1) + 2*L*Real.logb 2 q
def sixRate (N L d K : ℕ) (p q : ℝ) :=
  let M := (L*d : ℕ)
  ((M:ℝ)*bit N + single L d K p q) / ((M:ℝ)*6)
variable {L d K : ℕ}

private lemma transfer {t N : ℕ} {p q : ℝ} (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L)
    (hn : 0<N) (hp : 0<p) (hp' : p ≤ 1) (hq : 0<q)
    (hc : ∀ π : Equiv.Perm (Ends L d),
      ∃ A : Books t ((L*d)*6), ZeroError A ∧
        (N:ℝ)^(L*d) * (growth (regular π) p * q^(2*L)) ≤ (Fintype.card (Message A) : ℝ)) :
    sixRate N L d K p q ≤ capacity t := by
  obtain ⟨π,hπ⟩ := exists_regular hd hK hL hp.le
  obtain ⟨A,ha,h⟩ := hc π
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hz := Z_pos hd hK hL
  have hsize : 0 < L*d*6 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by decide)
  have he := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hπ (pow_pos hq (2*L)).le) (pow_pos hN (L*d)).le).trans h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Nat.cast_mul 2 L,
    Nat.cast_ofNat] at hl
  apply le_trans _ (lower_transfer hsize A ha)
  rw [rate_eq_log_card ha, Nat.cast_mul (L*d) 6, Nat.cast_ofNat, sixRate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ hl
  exact add_le_add_right (add_le_add_left (forest_log hd hK hL hp hp') _) _

theorem estimate_two (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) :
    sixRate 240 L d K (1/5) (Q d (7/8) 1) ≤ capacity 2 := by
  apply transfer hd hK hL (by decide) (by norm_num) (by norm_num)
    (Q_pos _ _ (by norm_num) (by norm_num))
  intro π
  have h := graph_two (regular π) d (regular_degree π)
  rw [show Fintype.card (Ends L d) = L*d by simp [Ends]] at h
  simpa only [Fintype.card_fin, Fintype.card_sum, two_mul, Nat.cast_ofNat] using h

theorem estimate_three (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) :
    sixRate 600 L d K (2/5) (Q d (4/5) 2) ≤ capacity 3 := by
  apply transfer hd hK hL (by decide) (by norm_num) (by norm_num)
    (Q_pos _ _ (by norm_num) (by norm_num))
  intro π
  have h := graph_three (regular π) d (regular_degree π)
  rw [show Fintype.card (Ends L d) = L*d by simp [Ends]] at h
  simpa only [Fintype.card_fin, Fintype.card_sum, two_mul, Nat.cast_ofNat] using h

end AdderBounds.Graph.Config
