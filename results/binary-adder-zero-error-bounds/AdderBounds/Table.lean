module

public import AdderBounds.Outer
public import AdderBounds.SevenRate
public import AdderBounds.Sixes
public import AdderBounds.FourRate

@[expose] public section
/-! # All seven strict lower bounds (Theorem 3)
The six- and eight-sender products use an independent permutation for
the second graph and two strict finite rate certificates. -/
noncomputable section
namespace AdderBounds.Graph.Config
theorem twin_estimate {A C : Type} [Fintype A] [Fintype C] [Nonempty A] [Nonempty C]
    [DecidableEq A] {t w L d K : ℕ} {T : DualTable A C (Word w ℕ)}
    {i j : A} (hne : i ≠ j) (ht : ∃ read, Recovers T i j read)
    (he : ∀ (g h : Ends L d → Edge (Fin L ⊕ Fin L)) (z s : Fin L ⊕ Fin L → ℤ),
      Emits t (dualOut g h z s i j T))
    (hw : 0 < w) (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) (hm : 4*K ≤ L*d) :
    let M := L*d
    ((M:ℝ)*bit (Fintype.card A * 4 * Fintype.card C) +
      2*single L d K (1/Fintype.card A) (central d) + overlap M (2*K)) / ((M:ℝ)*w) ≤
      capacity t := by
  intro M
  obtain ⟨read,ht⟩ := ht
  have p : 0 < fraction ({i}:Finset A) := by
    simp [fraction,Fintype.card_pos]
  obtain ⟨g,h,z,s,hn,hlog⟩ := twin_gain {i} {j} hd hK hL hm (by simpa using hne) p
    (by simp [fraction])
  have hi := dual_injective g h z s i j hne ht
  have hc : Fintype.card (Ends L d) = M := by simp [Ends,M]
  have hm' : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hC : 0 < Fintype.card C := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hr := (he g h z s).lower (by rw [dual_card]; exact Nat.mul_pos hn (by positivity))
    hi (by rw [hc]; exact Nat.mul_pos hm' hw)
  rw [dual_card,hc,bit_mul hn (by positivity),bit_pow] at hr
  rw [show fraction ({i}:Finset A) = 1/Fintype.card A by simp [fraction]] at hlog
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hr
  rw [bit_mul (by positivity) hC]
  unfold M
  linarith only [hlog]

set_option maxHeartbeats 1100000 in
private theorem six_rate :
    2.0104726 < (70000000000*bit 256 + 2 * single 1000000000 70 978500000 (1/4) (central 70) + overlap 70000000000 (2 * 978500000)) / (70000000000*4) := by
  have h1 := lower_bit (u:=256) (e:=8) (r:=0)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=978500000) (e:=30) (r:=134003390002608)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := upper_bit (u:=21500000) (e:=25) (r:=642166675751321)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := lower_bit (u:=67516500000) (e:=35) (r:=974521066391553)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=66538000000) (e:=36) (r:=46540548782562)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := upper_bit (u:=70000000000) (e:=37) (r:=973364128731578)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=1957000000) (e:=30) (r:=865996609651050)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=68043000000) (e:=35) (r:=985727699023559)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=70) (e:=6) (r:=129283016900189)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=70000000001) (e:=37) (r:=973364128710969)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h12 := lower_bit (u:=112186277816662845432) (e:=66) (r:=604458119504729)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h13 := upper_bit (u:=66086000000) (e:=36) (r:=56374374983827)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hp4 := lower_frac (u:=1) (v:=4) (e:=2) (r:=0)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  unfold single
  rw [central_log 70, show Nat.fast_choose 70 (70/2) = 112186277816662845432 by decide +kernel]
  norm_num [overlap,H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hp4]
set_option maxHeartbeats 1100000 in
private theorem eight_rate :
    2.1684421 < (268000000000*bit 8192 + 2 * single 1000000000 268 989000000 (1/8) (central 268) + overlap 268000000000 (2 * 989000000)) / (268000000000*6) := by
  have h1 := lower_bit (u:=8192) (e:=13) (r:=0)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=989000000) (e:=30) (r:=118604719875637)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := upper_bit (u:=11000000) (e:=24) (r:=608999811827608)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := lower_bit (u:=264063000000) (e:=37) (r:=942091211444521)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=263074000000) (e:=38) (r:=63322284393591)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := upper_bit (u:=268000000000) (e:=38) (r:=36557955543302)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=1978000000) (e:=30) (r:=881395279778017)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=266022000000) (e:=37) (r:=952754604865867)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=268) (e:=8) (r:=66089190434880)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=268000000001) (e:=38) (r:=36557955537918)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h12 := lower_bit (u:=23094383743338135755397323563053555684614993115089567470223488079811198709347240) (e:=263) (r:=639861545323430)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h13 := upper_bit (u:=264044000000) (e:=38) (r:=58012597496915)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hp8 := lower_frac (u:=1) (v:=8) (e:=3) (r:=0)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  unfold single
  rw [central_log 268, show Nat.fast_choose 268 (268/2) = 23094383743338135755397323563053555684614993115089567470223488079811198709347240 by decide +kernel]
  norm_num [overlap,H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hp8]

theorem six_lower : 2.0104726 < capacity 6 := by
  have h := twin_estimate (i:=0) (j:=3) (L:=1000000000) (d:=70) (K:=978500000)
    (by decide) six_short six_emits (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Fintype.card_fin,free6_card,Nat.cast_ofNat] at h
  exact lt_of_lt_of_le six_rate h

theorem eight_lower : 2.1684421 < capacity 8 := by
  have h := twin_estimate (i:=0) (j:=7) (L:=1000000000) (d:=268) (K:=989000000)
    (by decide) eight_short eight_emits (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Fintype.card_fin,free8_card,Nat.cast_ofNat] at h
  exact lt_of_lt_of_le eight_rate h
end AdderBounds.Graph.Config

namespace AdderBounds
open Graph.Config
theorem table_one : TableOne :=
  ⟨two_lower,three_lower,Four.four_lower,five_lower,six_lower,seven_lower,eight_lower⟩
end AdderBounds
