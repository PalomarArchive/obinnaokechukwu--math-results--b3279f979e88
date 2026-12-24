module
public import Patience.OrdersRectangleSerialCoreCost

/-! # Polynomial closure of the physical serial and ordinary-tape clock -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreTM2

def clockConstant (M : ℕ) :=
  (32+2*M)*(1+max 1 M*(2*(6+(32+2*M)*max 1 M)+3))

theorem tapeClock_quadratic (w T M : ℕ) :
    tapeClock w T M≤clockConstant M*(w+T+1)^2 := by
  let S:=w+T+1
  let C:=32+2*M
  let G:=max 1 M
  have hS : 1≤S := by omega
  have hp : fullClock w T M≤C*S := by
    unfold fullClock C S
    nlinarith
  have hw : w+1≤S := by omega
  have hh :
      1+G*(2*(6*(w+1)+fullClock w T M*G)+3)≤
        1+G*(2*(6*S+C*S*G)+3) := by gcongr
  calc
    tapeClock w T M ≤ (C*S)*(1+G*(2*(6*S+C*S*G)+3)) := by
      unfold tapeClock
      exact Nat.mul_le_mul hp hh
    _ ≤ (C*S)*(S+G*(2*(6*S+C*S*G)+3*S)) := by gcongr; omega
    _ = clockConstant M*S^2 := by unfold clockConstant C G; ring

theorem tapeClock_polynomial (w T M a d : ℕ) (hd : 1≤d)
    (h : T≤a*(w+1)^d) :
    tapeClock w T M≤clockConstant M*(a+1)^2*(w+1)^(2*d) := by
  have hw : w+1≤(w+1)^d := by
    exact Nat.le_pow hd
  have hs : w+T+1≤(a+1)*(w+1)^d := by
    rw [Nat.add_mul,one_mul]
    omega
  calc
    tapeClock w T M ≤ clockConstant M*(w+T+1)^2 := tapeClock_quadratic ..
    _ ≤ clockConstant M*((a+1)*(w+1)^d)^2 := by gcongr
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_comm d 2,←Nat.mul_assoc]

end Patience.Orders.Query.RectangleSerialCoreTM2
