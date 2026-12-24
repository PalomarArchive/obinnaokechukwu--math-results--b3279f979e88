module
public import Patience.OrdersBinaryPayoff

/-! # Binary circuitry for the positive-integer stock programs
A zero-th power returns one without evaluating its base. Consequently, if a
positive output fits in w bits then every value actually visited fits too.
Circuit operations are the verified binary add and multiply, not unit-cost
integer arithmetic. -/
@[expose] public section
namespace Patience.Orders.Binary

def powW (w b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let z := powW w b n; let u := mulW w z.1 b; (u.1,z.2+u.2)

theorem powW_spec (w b n : ℕ) (h0 : 0<b) (hb : b<2^w) (h : b^n<2^w) :
    powW w b n=(b^n,n*(w*(15*w))) := by
  induction n with
  | zero => simp [powW]
  | succ n ih =>
    have hh : b^n<2^w := (Nat.pow_le_pow_right h0 (Nat.le_succ n)).trans_lt h
    rw [pow_succ] at h
    simp [powW,ih hh,mulW_spec hh hb h,Nat.succ_mul,pow_succ]

inductive Positive | lit (n : ℕ) | add (x y : Positive) | mul (x y : Positive) | power (x : Positive) (n : ℕ)
deriving Inhabited,Repr

namespace Positive
def val : Positive → ℕ
  | lit n => n+1 | add x y => val x+val y | mul x y => val x*val y | power x n => val x^n

def ops : Positive → ℕ
  | lit _ => 0 | add x y | mul x y => ops x+ops y+1 | power x n => ops x+n

def run (w : ℕ) : Positive → ℕ × ℕ
  | lit n => (n+1,0)
  | add x y =>
    let a := run w x; let b := run w y; let c := plus w a.1 b.1; (c.1,a.2+b.2+c.2)
  | mul x y =>
    let a := run w x; let b := run w y; let c := mulW w a.1 b.1; (c.1,a.2+b.2+c.2)
  | power _ 0 => (1,0)
  | power x (n+1) =>
    let a := run w x; let c := powW w a.1 (n+1); (c.1,a.2+c.2)

theorem pos (x : Positive) : 0<val x := by
  induction x with
  | lit _ => exact Nat.succ_pos _
  | add _ _ ha hb => exact add_pos ha hb
  | mul _ _ ha hb => exact Nat.mul_pos ha hb
  | power _ _ ha => exact pow_pos ha _

def opPrice (w : ℕ) := w*(15*w)+14*w

theorem run_spec (w : ℕ) (e : Positive) (h : val e<2^w) :
    (run w e).1=val e ∧ (run w e).2≤ops e*opPrice w := by
  induction e with
  | lit _ => simp [run,val,ops]
  | add x y ix iy =>
    have he : val x+val y<2^w := h
    obtain ⟨hx,hc⟩ := ix (show val x<2^w by omega)
    obtain ⟨hy,hd⟩ := iy (show val y<2^w by omega)
    have hcost : 14*w≤opPrice w := by unfold opPrice; omega
    simp only [run,hx,hy,plus_spec he,val,ops,true_and,Nat.add_mul,one_mul]; omega
  | mul x y ix iy =>
    have he : val x*val y<2^w := h
    have hh := (Nat.le_mul_of_pos_right _ (pos y)).trans_lt he
    have hl := (Nat.le_mul_of_pos_left _ (pos x)).trans_lt he
    obtain ⟨hx,hc⟩ := ix hh; obtain ⟨hy,hd⟩ := iy hl
    have hcost : w*(15*w)≤opPrice w := by unfold opPrice; omega
    simp only [run,hx,hy,mulW_spec hh hl he,val,ops,true_and,Nat.add_mul,one_mul]; omega
  | power x n ih =>
    cases n with
    | zero => simp [val,run,ops]
    | succ n =>
      have he : val x^(n+1)<2^w := h
      have hl : val x<2^w := (by simpa only [pow_one] using Nat.pow_le_pow_right (pos x) (Nat.succ_le_succ (Nat.zero_le n)) : val x≤val x^(n+1)).trans_lt he
      obtain ⟨hx,hc⟩ := ih hl
      have hs := Nat.mul_le_mul_left (n+1) (show w*(15*w)≤opPrice w by unfold opPrice; omega)
      simp only [run,hx,powW_spec _ _ _ (pos x) hl he,val,ops,true_and]
      exact (Nat.add_le_add hc hs).trans_eq (Nat.add_mul _ _ _).symm

end Positive
end Patience.Orders.Binary
