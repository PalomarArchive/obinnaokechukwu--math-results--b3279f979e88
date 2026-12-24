module
public import Patience.OrdersBinaryPositive

/-! # Generate the actual stock/reserve factors by binary gate operations
Even a trial prefix that does not fit in R is polynomial in the input bit
length. The bounds here apply before the longest fitting prefix is selected. -/
@[expose] public section
namespace Patience.Orders.Binary
open _root_.Patience.Orders.Binary.Positive

def baseCode (j : ℕ) : Positive := .mul (.lit 3) (.add (.power (.lit 2) (2*(j+1)+1)) (.lit 0))
def raisedCode (j : ℕ) : Positive := .mul (.lit 35) (.add (.power (.lit 2) (2*j+1)) (.lit 0))
def exchangeCode (j m : ℕ) : Positive := .mul (.power (baseCode j) (12-m)) (.power (raisedCode j) m)
def reserveCode (j : ℕ) : ℕ → Positive
  | 0 => .lit 0
  | n+1 => .mul (.power (baseCode j) 12) (reserveCode (j+1) n)

theorem baseCode_val (j) : (baseCode j).val=baseFactor j := rfl
theorem raisedCode_val (j) : (raisedCode j).val=raisedFactor j := rfl
theorem exchangeCode_val (j m) : (exchangeCode j m).val=exchange j m := rfl

theorem reserveCode_val (j n) : (reserveCode j n).val=reserve j n := by
  induction n generalizing j with
  | zero => simp [reserveCode,val,reserve]
  | succ n ih => rw [reserveCode,val,reserve_succ,ih]; rfl

theorem baseCode_ops (j) : (baseCode j).ops=2*j+5 := by simp [baseCode,ops]; omega
theorem raisedCode_ops (j) : (raisedCode j).ops=2*j+3 := by simp [raisedCode,ops]
theorem exchangeCode_ops (j m) (hm : m≤12) : (exchangeCode j m).ops=4*j+21 := by
  simp only [exchangeCode,ops,baseCode_ops,raisedCode_ops]; omega

theorem reserveCode_ops (j n) : (reserveCode j n).ops≤n*(2*(j+n)+18) := by
  induction n generalizing j with
  | zero => simp [reserveCode,ops]
  | succ n ih =>
    simp only [reserveCode,ops,baseCode_ops]
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    rw [Nat.succ_mul n (2*(j+(n+1))+18)]; omega

theorem stock_append (j n) : stock j*reserve j n=stock (j+n) := by
  induction n generalizing j with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve_succ,←Nat.mul_assoc,show stock j*baseFactor j^12=stock (j+1) by simp [stock,Finset.prod_range_succ]]
    simpa only [show j+1+n=j+(n+1) by omega] using ih (j+1)

theorem reserveCode_width (j n L : ℕ) (h : j+n≤L) :
    (reserveCode j n).val < 2^(96*L^2+1) := by
  rw [reserveCode_val]
  have ha := (Nat.le_mul_of_pos_left (reserve j n) (stock_pos j)).trans_eq (stock_append j n)
  have he : 96*(j+n)^2≤96*L^2 := by gcongr
  have hh := (ha.trans (stock_le_power _)).trans (Nat.pow_le_pow_right (by decide : 0<2) he)
  rw [pow_succ]; have hp : 0<2^(96*L^2) := by positivity
  omega

theorem generatedReserve_spec (j n L : ℕ) (h : j+n≤L) :
    let w := 96*L^2+1
    (Positive.run w (reserveCode j n)).1=reserve j n ∧
    (Positive.run w (reserveCode j n)).2 ≤ n*(2*L+18)*opPrice w := by
  intro w
  obtain ⟨he,hc⟩ := Positive.run_spec w _ (reserveCode_width _ _ _ h)
  refine ⟨he.trans (reserveCode_val _ _),hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  exact (reserveCode_ops j n).trans (by gcongr)

end Patience.Orders.Binary
