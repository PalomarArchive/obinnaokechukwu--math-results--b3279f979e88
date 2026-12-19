module

public import AdderBounds.RateTransfer
public import AdderBounds.QCertificate
public import AdderBounds.LogCertificate

@[expose] public section
/-! # Strict finite lower bounds for two and three senders
Both rows use L=10^9. Each rational candidate for a logarithm is
checked by the kernel against a proven finite series inequality.
-/
noncomputable section
namespace AdderBounds.Graph.Config

private theorem two_rate :
    1.3204356 < sixRate 240 1000000000 90 979700000 (1/5) (Q 90 (7/8) 1) := by
  have h1 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := upper_bit (u:=979700000) (e:=30) (r:=132235200578465)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=20300000) (e:=25) (r:=725023608126907)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := lower_bit (u:=87193300000) (e:=36) (r:=343498230223163)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := upper_bit (u:=86213600000) (e:=37) (r:=672803581753951)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=90000000000) (e:=37) (r:=610794049472522)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := lower_bit (u:=1959400000) (e:=30) (r:=867764799075189)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=88040600000) (e:=36) (r:=357449926033758)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=240) (e:=7) (r:=906890595294412)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=90) (e:=6) (r:=491853096159327)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=90000000001) (e:=37) (r:=610794049456493)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hp := lower_frac (u:=1) (v:=5) (e:=3) (r:=678071904877798)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hq := lower_frac (u:=8939880703480) (v:=100000000000000) (e:=4) (r:=516399389816749)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hQ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) q_two
  norm_num [sixRate,single,H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hp,hq,hQ]

private theorem three_rate :
    1.5438587 < sixRate 600 1000000000 41 977800000 (2/5) (Q 41 (4/5) 2) := by
  have h1 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := upper_bit (u:=977800000) (e:=30) (r:=135035835508280)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=22200000) (e:=25) (r:=595943659006681)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := lower_bit (u:=39112000000) (e:=35) (r:=186892259267580)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := upper_bit (u:=38134200000) (e:=36) (r:=849633616398540)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=41000000000) (e:=36) (r:=745095141137597)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := lower_bit (u:=1955600000) (e:=30) (r:=864964164145376)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=39044400000) (e:=35) (r:=184396591374730)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=600) (e:=9) (r:=228818690416629)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=41) (e:=5) (r:=357552004494248)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=41000000001) (e:=36) (r:=745095141102410)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hp := lower_frac (u:=2) (v:=5) (e:=2) (r:=678071904877798)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hq := lower_frac (u:=9836455407733) (v:=100000000000000) (e:=4) (r:=654282340303604)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have hQ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) q_three
  norm_num [sixRate,single,H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hp,hq,hQ]

theorem two_lower : 1.3204356 < capacity 2 :=
  lt_of_lt_of_le two_rate (estimate_two (by decide) (by decide) (by decide))

theorem three_lower : 1.5438587 < capacity 3 :=
  lt_of_lt_of_le three_rate (estimate_three (by decide) (by decide) (by decide))

end AdderBounds.Graph.Config
