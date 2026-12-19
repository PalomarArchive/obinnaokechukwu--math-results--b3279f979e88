module

public import AdderBounds.Seven

@[expose] public section

/-! # Actual repeated lengths and strict lower bound -/

noncomputable section
namespace AdderBounds.Graph.Config
variable {Ω E V R W I J : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
variable (g : E → Edge V) (z : V → ℤ) (r : R → Edge W) (s : W → ℤ)
theorem seven_card (Ω I J : Type) [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq Ω] [DecidableEq I] [DecidableEq J] :
    Fintype.card (SevenInput g z r s Ω I J) =
    (Fintype.card (FlagBook g digit.active) * (scores g z).card)^Fintype.card I *
    (Fintype.card (FlagBook r shared.active) * (scores r s).card)^Fintype.card J *
    16^(Fintype.card Ω * 2) := by
  simp only [SevenInput,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,mul_pow]
  rw [show 16 = 4 * 2 * 2 by decide, mul_pow, mul_pow]
  ac_rfl

private theorem seven_log {L K P a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : ((L*66:ℕ):ℝ) * bit (4*2) + single L 66 K (1/4) (central 66) ≤ bit a)
    (h₂ : ((L*38:ℕ):ℝ) * bit (3*2) + single L 38 P (1/3) (central 38) ≤ bit b) :
    ((L*1254:ℕ):ℝ)*bit 98304 + 33*single L 38 P (1/3) (central 38) +
      38*single L 66 K (1/4) (central 66) ≤ bit (a^38*b^33*16^(L*1254*2)) := by
  have hbase : bit 98304 = 2*bit (4*2) + bit (3*2) + 2*bit 16 := by
    rw [show 98304 = (4*2)^2 * (3*2) * 16^2 by decide, bit_mul (by decide) (by decide),
      bit_mul (by decide) (by decide), bit_pow, bit_pow, Nat.cast_ofNat]
  rw [bit_mul (by positivity) (by positivity), bit_mul (by positivity) (by positivity), bit_pow,
    bit_pow, bit_pow,hbase]
  push_cast at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 38),
    mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 33)]

theorem seven_estimate {L K P : ℕ} (hk : 2 ≤ K) (hk' : K ≤ L) (hp : 2 ≤ P) (hp' : P ≤ L) :
    let M := L*1254
    ((M:ℝ)*bit 98304 + 33*single L 38 P (1/3) (central 38) +
      38*single L 66 K (1/4) (central 66)) / ((M:ℝ)*8) ≤ capacity 7 := by
  intro M
  obtain ⟨π,z,ha,h₁⟩ := pair_gain digit.active (by decide : 2 ≤ 66) hk hk'
    (by rw [digit_fraction]; norm_num)
  obtain ⟨σ,s,hb,h₂⟩ := pair_gain shared.active (by decide : 2 ≤ 38) hp hp'
    (by rw [shared_fraction]; norm_num)
  rw [digit_fraction,Fintype.card_fin] at h₁
  rw [shared_fraction,Fintype.card_fin] at h₂
  let ρ : Fin M × Bool ≃ Fin 38 × Ends L 66 := Fintype.equivOfCardEq (by
    simp [Ends,M]
    ring)
  let τ : Fin M ≃ Fin 33 × Ends L 38 := Fintype.equivOfCardEq (by
    simp [Ends,M]
    ring)
  have hm : 0 < M := Nat.mul_pos (by omega) (by decide)
  have hn : 0 < Fintype.card (Fin M × Bool) * 4 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    positivity
  have hc : 0 < Fintype.card (SevenInput (regular π) z (regular σ) s (Fin M) (Fin 38) (Fin 33)) := by
    rw [seven_card]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos ha _) (pow_pos hb _)) (by positivity)
  have hr := (seven_emits (regular π) z (regular σ) s ρ τ).lower hc (seven_injective _ _ _ _ _ _) hn
  rw [seven_card,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    mul_assoc (M:ℝ),show (2:ℝ)*4=8 by norm_num] at hr
  exact le_trans (div_le_div_of_nonneg_right (seven_log ha hb h₁ h₂) (by positivity)) hr
set_option maxHeartbeats 1100000 in
private theorem seven_rate :
    2.0832866 < (1254000000000*bit 98304 + 33 * single 1000000000 38 971300000 (1/3) (central 38) + 38 * single 1000000000 66 977900000 (1/4) (central 66)) / (1254000000000*8) := by
  have h1 := lower_bit (u:=98304) (e:=16) (r:=584962500518563)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=971300000) (e:=30) (r:=144658279227321)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := upper_bit (u:=28700000) (e:=25) (r:=225452598809415)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := lower_bit (u:=35938100000) (e:=35) (r:=64795086329080)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=34966800000) (e:=36) (r:=974733277497444)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := upper_bit (u:=38000000000) (e:=36) (r:=854719632274130)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=1942600000) (e:=30) (r:=855341720426335)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=36057400000) (e:=35) (r:=69576320596471)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=38) (e:=5) (r:=247927513357718)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=38000000001) (e:=36) (r:=854719632236167)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h12 := lower_bit (u:=35345263800) (e:=35) (r:=40797858377058)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h13 := upper_bit (u:=977900000) (e:=30) (r:=134888298049401)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h14 := upper_bit (u:=22100000) (e:=25) (r:=602456965963100)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h15 := lower_bit (u:=63563500000) (e:=35) (r:=887479514624960)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h16 := upper_bit (u:=62585600000) (e:=36) (r:=134888298049401)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h17 := upper_bit (u:=66000000000) (e:=36) (r:=58253026635108)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h18 := lower_bit (u:=1955800000) (e:=30) (r:=865111701604254)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h19 := lower_bit (u:=64044200000) (e:=35) (r:=898348871040060)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h20 := lower_bit (u:=66) (e:=6) (r:=44394119343076)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h21 := upper_bit (u:=66000000001) (e:=36) (r:=58253026613247)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h22 := lower_bit (u:=7219428434016265740) (e:=62) (r:=646590330449500)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have hp3 := lower_frac (u:=1) (v:=3) (e:=2) (r:=415037499135098)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hp4 := lower_frac (u:=1) (v:=4) (e:=2) (r:=0)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  unfold single
  rw [central_log 38, show Nat.fast_choose 38 (38/2) = 35345263800 by decide +kernel]
  rw [central_log 66, show Nat.fast_choose 66 (66/2) = 7219428434016265740 by decide +kernel]
  norm_num [H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hp3, hp4]

theorem seven_lower : 2.0832866 < capacity 7 := by
  apply lt_of_lt_of_le _ (seven_estimate (L:=1000000000) (K:=977900000) (P:=971300000)
    (by decide) (by decide) (by decide) (by decide))
  exact seven_rate
end AdderBounds.Graph.Config
