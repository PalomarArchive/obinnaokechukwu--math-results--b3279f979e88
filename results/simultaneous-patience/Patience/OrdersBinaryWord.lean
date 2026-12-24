module
public import Patience.OrdersOracleRectangle

/-! # Fixed-width binary wires and a ripple-borrow circuit
Each output bit is computed from two input bits and one incoming borrow. The
price counts truth gates; conversion between lists of wires and their integer
meaning is kept explicit, rather than assuming unit-cost arithmetic. -/
@[expose] public section
namespace Patience.Orders.Binary

def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat+2*value bs

def bits : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,n => decide (n%2=1)::bits w (n/2)

theorem bits_length (w n : ℕ) : (bits w n).length=w := by induction w generalizing n <;> simp [bits, *]

theorem value_lt (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [value,pow_succ'] <;> omega

theorem value_bits {w n : ℕ} (h : n<2^w) : value (bits w n)=n := by
  induction w generalizing n with
  | zero => simp at h; simp [bits,value,h]
  | succ w ih =>
    have hh : n/2 < 2^w := by rw [pow_succ] at h; omega
    simp only [bits,value,ih hh]
    by_cases hz : n%2=1 <;> simp [hz] <;> omega

/-- XOR is the usual (a ∨ b) ∧ ¬(a ∧ b) four-gate expression. -/
def bx (a b : Bool) := (a || b) && !(a && b)

def cell (a b c : Bool) : Bool × Bool :=
  let t := bx a b
  (bx t c, ((!a) && b) || ((!t) && c))

theorem cell_arithmetic : ∀ a b c : Bool, a.toNat+2*(cell a b c).2.toNat=
    b.toNat+c.toNat+(cell a b c).1.toNat := by decide

def subtract : List Bool → List Bool → Bool → List Bool × Bool
  | a::as,b::bs,c =>
    let d := cell a b c
    let e := subtract as bs d.2
    (d.1::e.1,e.2)
  | _,_,c => ([],c)

theorem subtract_length (xs ys : List Bool) (h : xs.length=ys.length) (b : Bool) :
    (subtract xs ys b).1.length=xs.length := by
  induction xs generalizing ys b with
  | nil => cases ys <;> simp_all [subtract]
  | cons a as ih => cases ys with
    | nil => simp at h
    | cons v vs => simp only [List.length_cons,Nat.succ.injEq] at h; simp [subtract,ih _ h]

theorem subtract_spec (xs ys : List Bool) (h : xs.length=ys.length) (c : Bool) :
    value xs + 2^xs.length*(subtract xs ys c).2.toNat =
      value ys+c.toNat+value (subtract xs ys c).1 := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [subtract,value]
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have H := ih bs h (cell a b c).2
      have D := cell_arithmetic a b c
      simp only [value,subtract,List.length_cons,pow_succ']
      nlinarith only [H,D]

end Patience.Orders.Binary
