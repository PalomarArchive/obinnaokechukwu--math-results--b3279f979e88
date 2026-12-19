module

public import AdderBounds.Local
public import AdderBounds.Two

@[expose] public section

/-! # Scalar feasible set and single four-weight Gibbs witness -/

noncomputable section
open Real Set
namespace AdderBounds.Relax
open Spin
def admissible := {s : ℝ | s ∈ Icc 0 2 ∧
  ∀ z : ℝ, 0 < z → s + f z s ≤ logb 2 (2+(2:ℝ)^z) - z/2}
def scalar := sSup admissible
def testQ : ℝ := 0.09722848
def anchor : ℝ := 0.06943725
def a := (1-testQ+anchor)/(1+2*anchor)
def b := 2*(1-testQ-anchor)/(1-2*anchor)
def c' := 2*(testQ-anchor)/(1-2*anchor)
def e := (testQ+anchor)/(1+2*anchor)
def gainLog (u k : ℝ) :=
  cell u 0 k * log a + cell u 0 (-k) * log b +
    cell (-u) 0 (-k) * log c' + cell (-u) 0 k * log e

/-- The lower endpoint is rounded down term by term, the upper endpoint has 22
units of headroom. A signed shift handles both sides of one. -/
theorem shifted {x : ℝ} {n m r : ℕ} {j : ℤ} (h : 0 < x)
    (he : x * 2^j = (n:ℝ)/m) (hm : 0 < m) (hn : m ≤ n) (hb : n ≤ 2*m)
    (hr : Precise.floorSum n m 21 = r) :
    (r:ℝ)/Precise.scale ≤ log x + j*log 2 ∧
    log x + j*log 2 ≤ ((r:ℝ)+22)/Precise.scale := by
  have h' := Precise.series hm hn hb hr
  rw [←he,log_mul h.ne' (by positivity),log_zpow] at h'
  exact h'

private theorem cell_bound {x r Z : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hZ : 0 < Z) (t : ℝ) :
    negMulLog x + x*(t+log r) ≤ x*log Z + r*exp t/Z - x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp only [negMulLog_zero,zero_mul,zero_add,sub_zero]; positivity
  have hp : 0 < r*exp t/Z := by positivity
  have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp h)) h.le
  rw [log_div hp.ne' h.ne',log_div (by positivity) hZ.ne',log_mul hr.ne' (exp_pos t).ne',
    log_exp,mul_sub x (_/x),mul_div_cancel₀ _ h.ne'] at g
  unfold negMulLog
  linarith only [g]

theorem gibbs {u k : ℝ} (h : valid u 0 k) (t : ℝ) :
    H u 0 k + t*(1+k)/2 + gainLog u k ≤ log (2+exp t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := closed_cells h
  rw [neg_zero] at h₂ h₄
  have hZ : 0 < 2+exp t := by positivity
  have ha := cell_bound h₁ (by norm_num [a,testQ,anchor] : 0 < a) hZ t
  have hb := cell_bound h₂ (by norm_num [b,testQ,anchor] : 0 < b) hZ 0
  have hc := cell_bound h₃ (by norm_num [c',testQ,anchor] : 0 < c') hZ 0
  have he := cell_bound h₄ (by norm_num [e,testQ,anchor] : 0 < e) hZ t
  have hz : a*exp t/(2+exp t) + b*exp 0/(2+exp t) +
      c'*exp 0/(2+exp t) + e*exp t/(2+exp t) = 1 := by
    rw [←add_div,←add_div,←add_div,div_eq_iff hZ.ne',exp_zero]
    have h₅ : a+e=1 := by norm_num [a,e,testQ,anchor]
    have h₆ : b+c'=2 := by norm_num [b,c',testQ,anchor]
    linarith only [h₆,congrArg (fun s => s * exp t) h₅]
  rw [H,neg_zero,gainLog]
  unfold cell at ha hb hc he ⊢
  linarith only [ha,hb,hc,he,hz]

private theorem log_a : -0.1582252076559 < log a ∧ log a < -0.15822520765588 := by
  have h := shifted (x:=a) (n:=97220877) (m:=56943725) (r:=53492197290404933881) (j:=1)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_b : 0.66034177219849 < log b ∧ log b < 0.66034177219851 := by
  have h := shifted (x:=b) (n:=83333427) (m:=43056275) (r:=66034177219850850098) (j:=0)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_c : -2.74037257068873 < log c' ∧ log c' < -2.74037257068871 := by
  have h := shifted (x:=c') (n:=44465968) (m:=43056275) (r:=3221615155105203640) (j:=4)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_e : -1.9218055832659 < log e ∧ log e < -1.92180558326588 := by
  have h := shifted (x:=e) (n:=66666292) (m:=56943725) (r:=15763595841394382852) (j:=3)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_test : -2.33069160631784 < log testQ ∧ log testQ < -2.33069160631782 := by
  have h := shifted (x:=testQ) (n:=607678) (m:=390625) (r:=44189711592194124176) (j:=4)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_otherTest : -0.10228578083676 < log (1-testQ) ∧ log (1-testQ) < -0.10228578083674 := by
  have h := shifted (x:=(1-testQ)) (n:=2821161) (m:=1562500) (r:=59086139972319512648) (j:=1)
    (by norm_num [testQ,anchor,a,b,c',e]) (by norm_num [testQ,anchor,a,b,c',e]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem endpoints : 0 < gainLog (1-2*testQ) (-1) ∧ 0 < gainLog (1-2*testQ) 1 := by
  unfold gainLog cell testQ
  constructor <;> linarith only [log_a.1,log_a.2,log_b.1,log_b.2,log_c.1,log_c.2,log_e.1,log_e.2]

theorem positive {k : ℝ} (hk : |k| ≤ 1) : 0 < gainLog (1-2*testQ) k := by
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  have h₁ := mul_nonneg (show 0 ≤ 1-k by linarith) endpoints.1.le
  have h₂ := mul_nonneg (show 0 ≤ 1+k by linarith) endpoints.2.le
  have h : 0 < (1-k)*gainLog (1-2*testQ) (-1) + (1+k)*gainLog (1-2*testQ) 1 := by
    rcases hu.lt_or_eq with hu|hu
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) endpoints.1) h₂
    · exact add_pos_of_nonneg_of_pos h₁ (mul_pos (by linarith) endpoints.2)
  unfold gainLog cell at h ⊢
  linarith only [h]

theorem strict : 1.460148 < 1+bitH testQ := by
  rw [bitH,←sub_lt_iff_lt_add',lt_div_iff₀ base_pos,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hx := log_test
  have hy := log_otherTest
  unfold negMulLog testQ at *
  linarith only [hx.2,hy.2,Scalar.log_two.2]

private theorem fair_opt (d u : ℝ) :
    gain d u 0 + E u + log 2 + L d / 2 =
    H u 0 (c d u 0) + L d*(1+c d u 0)/2 := by
  have he : c (-d) u 0 = -c d u 0 := by simpa only [neg_zero] using reflect d u 0
  have hh (k : ℝ) : H u 0 (-k) = H u 0 k := by simp only [H,neg_neg,neg_zero]; ring
  rw [gain,opt,opt,energy,energy,he,hh,L_neg,E_zero]
  ring

theorem witness : 1+bitH testQ ∈ admissible := by
  constructor
  · have he : binEntropy testQ ≤ log 2 := binEntropy_le_log_two
    have h : bitH testQ ≤ 1 := (div_le_one base_pos).mpr he
    exact ⟨by linarith only [strict],by linarith⟩
  intro z hz
  let u := 1-2*testQ
  let d := fieldOf z
  let k := c d u 0
  have hx : |u| ≤ 1 := by norm_num [u,testQ]
  have hd : d ∈ Ioo (0:ℝ) 1 := (field_eq hz).1
  have hv : valid u 0 k := (best (abs_small hd) hx (by norm_num : |(0:ℝ)| ≤ 1)).1
  have hk : |k| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [hv.1,abs_nonneg (u+0)],by linarith only [hv.2,abs_nonneg (u-0)]⟩
  have h : gain d u 0 + E u + log 2 + L d / 2 ≤ log (2+exp (L d)) := by
    rw [fair_opt]
    exact (le_add_of_nonneg_right (positive hk).le).trans (gibbs hv (L d))
  have hf := (local_envelope hz).2.2.1 testQ (by norm_num [testQ])
  have hl : L d = z * log 2 := (field_eq hz).2
  have hr : (2:ℝ)^z = exp (L d) := by rw [rpow_def_of_pos (by norm_num),hl,mul_comm]
  rw [hf,B,show (1:ℝ)-2*(1/2)=0 by norm_num,gain_comm,hr,
    ← mul_le_mul_iff_left₀ base_pos,Real.logb,bitH,sub_mul,add_mul,add_mul,one_mul,
    div_mul_cancel₀ _ base_pos.ne',div_mul_cancel₀ _ base_pos.ne',div_mul_cancel₀ _ base_pos.ne']
  have he : E u = binEntropy testQ := at_mean _
  rw [he] at h
  change log 2 + binEntropy testQ + gain d u 0 ≤ _ - z/2*log 2
  linarith only [h,hl]

theorem lower : 1.460148 < scalar :=
  strict.trans_le (le_csSup ⟨2,fun _ hs => hs.1.2⟩ witness)

end AdderBounds.Relax
