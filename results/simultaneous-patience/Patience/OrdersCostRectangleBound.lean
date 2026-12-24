module
public import Patience.OrdersCostRectangle

/-! # Bound the charged rectangle computation by one external bit width
The displayed budget is an explicit polynomial for each fixed A. It is
a numeric gate subtotal, not a bound on a bit-level machine execution. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary

theorem cap_le_size (t : ℕ) : cap t≤t := by
  by_cases h : 3≤t
  · have hq := (cap_max t h).1
    have hl := Nat.le_mul_self (cap t)
    omega
  · simp [cap,Nat.sub_eq_zero_of_le (by omega : t≤3)]

theorem cap_bits_le {w t : ℕ} (hw : 0<w) (ht : t<2^w) : inputLength (cap t)≤w :=
  Nat.log_lt_of_lt_pow' (ne_of_gt hw) ((cap_le_size t).trans_lt ht)

theorem rectangleBill_mono (A w : ℕ) {u v : ℕ} (h : u≤v) :
    rectangleBill A u w≤rectangleBill A v w := by
  unfold rectangleBill squareSelectedBill squareLargeBill squareSetupBill gameBill
    widthBill widthPrice B D levelBudget initWidth logCost prepPoly
  dsimp
  simp only [logCost,D]
  gcongr

theorem rectangleRun_width_spec (A w m n rank q i j : ℕ) (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<2^w) (hj : j<2^w) (hpos : 0<rank) (hw : 3<2^w) (hq : q<2^w) :
    (rectangleRun A w m n rank q i j hm hn hk hi hj hpos hw).1=rectPayoff A m n rank q i j ∧
    (rectangleRun A w m n rank q i j hm hn hk hi hj hpos hw).2≤rectangleBill A w w := by
  obtain ⟨he,hc⟩ := rectangleRun_spec A w m n rank q i j hm hn hk hi hj hpos hw hq
  have hm' := (min_le_left m n).trans_lt hm
  have ht : min m n-rank+1<2^w := by omega
  have hw' : 0<w := by
    by_contra h
    have hw0 : w=0 := by omega
    simp [hw0] at hw
  exact ⟨he,hc.trans (rectangleBill_mono A w (cap_bits_le hw' ht))⟩

end Patience.Orders.Query
