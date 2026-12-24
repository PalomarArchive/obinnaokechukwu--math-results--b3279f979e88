module
public import Patience.SharpInputs
/-! # Reserve actions and obtain a Hadamard order at the effective dimension -/
@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

def reserve (z : ℕ) := 7000*(z+2)+100

theorem encoded_order_bound {N h q z : ℕ} (hn : 2^128≤N) (hh : h≤N)
    (hpoly : q≤N^z) :
    1+66*(5+84*(Nat.log 2 (h*q)+1))+Profile.allowance N≤reserve z*Profile.widthLog N := by
  let K := Profile.widthLog N
  have hK : 1≤K := Nat.succ_pos _
  have hnp : 0<N := (by decide : 0<2^128).trans_le hn
  have hNK : N<2^K := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have hm : h*q ≤ N^(z+1) := by simpa [pow_succ,mul_comm] using Nat.mul_le_mul hh hpoly
  have hz : h*q < 2^(K*(z+1)) := by
    rw [pow_mul]; exact hm.trans_lt (Nat.pow_lt_pow_left hNK (Nat.succ_ne_zero z))
  have hl := Nat.log_lt_of_lt_pow' ((Nat.mul_pos hK (Nat.succ_pos z)).ne') hz
  have ha := (Profile.pack N hn).2.2.2.2
  change Profile.allowance N≤60*K at ha
  unfold reserve
  change _ ≤ (7000*(z+2)+100)*K
  nlinarith [Nat.succ_le_of_lt hl]

set_option maxRecDepth 18000 in
/-- One numeric coefficient controls the amount spent on completion, binary
wires and the game conversion. No asymptotic is silently applied with q
fixed while q varies. -/
theorem select_order {D X H z N d q : ℕ}
    (hord : ∀ x≥X, ∃ h, Orders.Available h ∧ h≤x ∧ x-h≤D*Profile.widthLog x)
    (hn : 2^128≤N) (hd : d≤N) (hpoly : q≤N^z)
    (hlarge : (reserve z+D+X+H+z+5)*Profile.widthLog N≤d) :
    ∃ h, Orders.Available h ∧ 0<h ∧ H≤h ∧ h≤d ∧
      (z*Profile.widthLog N)≤h ∧ d-h≤(reserve z+D)*Profile.widthLog N ∧
      h+1+66*(5+84*(Nat.log 2 (h*q)+1))+Profile.allowance N≤d := by
  let K := Profile.widthLog N
  let R := reserve z*K
  let x := d-R
  have hK : 1≤K := Nat.succ_pos _
  have hxsize : R+D*K+X*K+H*K+z*K+5*K≤d := by
    dsimp only [R,K]; simpa only [Nat.add_mul] using hlarge
  have hk (t : ℕ) : t≤t*K := Nat.le_mul_of_pos_right t hK
  have hbes : R+x=d := by dsimp only [x]; omega
  have hxX : X≤x := by have := hk X; omega
  obtain ⟨h,hav,hhx,hgap⟩ := hord x hxX
  have hxN : x≤N := by omega
  have hm : Profile.widthLog x≤K := Nat.add_le_add_right (Nat.log_mono_right hxN) 1
  have hgap' := hgap.trans (Nat.mul_le_mul_left D hm)
  have hhN : h≤N := hhx.trans hxN
  have hc := encoded_order_bound hn hhN hpoly
  change _≤R at hc
  refine ⟨h,hav,by omega,by have := hk H; omega,by omega,by change z*K≤h; omega,?_,?_⟩
  · change d-h≤(reserve z+D)*K
    rw [Nat.add_mul]; change d-h≤R+D*K; omega
  · have H1 : h+R≤d := by omega
    have H2 := Nat.add_le_add_left hc h
    omega

end
end Patience.Sharp
