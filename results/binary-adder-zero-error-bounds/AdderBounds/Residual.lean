module

public import AdderBounds.Decay
public import AdderBounds.Repeat

@[expose] public section

/-! # Repeat each code 500 times and pass to unrestricted capacity -/

noncomputable section
namespace AdderBounds
namespace Residual
open Spin
theorem uniform {r : ℕ} (hr : 0 < r) (P Q : Law (Bits (500*r)))
    (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    P.entropy+Q.entropy ≤ ((500*r:ℕ):ℝ)*(1.4601495-0.013*0.00164/1.16) := by
  have h := penalized P Q hi
  have h₀ := spent_mono P Q (Nat.zero_le (500*r))
  rw [spent_zero] at h₀
  have ht : T P Q (500*r) ≤ ((500*r:ℕ):ℝ)*1.4601495 := by
    rw [initial]
    linarith only [h,mul_nonneg coef_nonneg h₀]
  have he := charge hr (evolution P Q hi) ht
  unfold coef at h
  linarith only [h,he]
end Residual

theorem appendix_upper : capacity 2 ≤ 1.4601495-0.013*0.00164/1.16 := by
  apply upper_transfer
  intro n hn A he
  obtain ⟨M,hM,_,e⟩ := repeat_code hn (by decide : 0 < 500) A he
  obtain ⟨G,H,hi,hr⟩ := Bin.split (l:=1) (m:=1) M hM
  obtain ⟨ha,hb,hc⟩ := hi 0 0
  have h := Residual.uniform hn (G.input 0) (H.input 0) hc
  rw [Bin.sum_entropy G _ ha,Bin.sum_entropy H _ hb] at h
  rw [←e,hr,div_le_iff₀ (by positivity),mul_comm _ ((500*n:ℕ):ℝ)]
  exact h

theorem residual_converse : capacity 2 < 1.460132 :=
  appendix_upper.trans_lt (by norm_num)

theorem residual_separation : capacity 2 < Relax.scalar :=
  residual_converse.trans ((by norm_num : (1.460132:ℝ)<1.460148).trans Relax.bracket.1)
end AdderBounds
