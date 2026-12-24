module
public import Patience.OrdersBinaryTernary

/-! # A gate-metered schoolbook multiplier
Binary addition uses the same verified subtractor: subtract the bitwise
complement with incoming borrow one. The multiplier shifts the partial
product and masks the addend by the next input bit. -/
@[expose] public section
namespace Patience.Orders.Binary

theorem complement_value (xs : List Bool) :
    value xs+value (xs.map (!·))+1=2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp [value,pow_succ'] <;> omega

def invertWires : List Bool → List Bool × ℕ
  | [] => ([],0)
  | x::xs => let b := (gate (!x)).run 0; let t := invertWires xs; (b.1::t.1,b.2+t.2)

theorem invertWires_spec (xs : List Bool) : invertWires xs=(xs.map (!·),xs.length) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [invertWires,ih,gate,StateT.run,Nat.add_comm]

def plus (w x y : ℕ) : ℕ × ℕ :=
  let a := bits w x; let b := invertWires (bits w y)
  let z := measuredSub a b.1 true
  (value z.1.1,b.2+z.2)

theorem plus_spec {w x y : ℕ} (h : x+y<2^w) : plus w x y=(x+y,14*w) := by
  have hx : x<2^w := by omega
  have hy : y<2^w := by omega
  let xs := bits w x; let ys := bits w y
  have hl : xs.length=(ys.map (!·)).length := by simp [xs,ys,bits_length]
  have hs := subtract_spec xs (ys.map (!·)) hl true
  have hv := value_lt (subtract xs (ys.map (!·)) true).1
  rw [subtract_length _ _ hl] at hv
  have h1 : xs.length=w := bits_length ..
  have h2 : ys.length=w := bits_length ..
  rw [h1] at hv hs
  have hc := complement_value ys
  rw [h2,show value ys=y from value_bits hy] at hc
  rw [show value xs=x from value_bits hx] at hs
  simp only [Bool.toNat_true] at hs
  dsimp only [plus]
  rw [show bits w x=xs from rfl,show bits w y=ys from rfl,invertWires_spec,measuredSub_spec _ _ hl true,h1,h2]
  have hh : value (subtract xs (ys.map (!·)) true).1=x+y := by
    cases he : (subtract xs (ys.map (!·)) true).2 <;> simp [he] at hs <;> omega
  rw [hh]; congr 1; omega

def mask (b : Bool) : List Bool → List Bool × ℕ
  | [] => ([],0)
  | h::t => let z := (gate (b && h)).run 0; let r := mask b t; (z.1::r.1,z.2+r.2)

theorem mask_spec (b : Bool) (xs : List Bool) :
    value (mask b xs).1=b.toNat*value xs ∧ (mask b xs).2=xs.length := by
  induction xs with
  | nil => simp [mask,value]
  | cons h t ih => cases b <;> simp_all [mask,value,gate,StateT.run,Nat.add_comm]

def product (w y : ℕ) : List Bool → ℕ × ℕ
  | [] => (0,0)
  | b::xs =>
    let v := product w y xs
    let u := mask b (bits w y)
    let z := plus w (2*v.1) (value u.1)
    (z.1,v.2+u.2+z.2)

theorem product_spec (w y : ℕ) (hy : y<2^w) (xs : List Bool) (hf : value xs*y<2^w) :
    product w y xs=(value xs*y,xs.length*(15*w)) := by
  induction xs with
  | nil => simp [product,value]
  | cons b xs ih =>
    have he : value (b::xs)*y = 2*(value xs*y)+b.toNat*y := by simp [value]; ring
    rw [he] at hf
    have hsmall : value xs*y<2^w := by omega
    have hm := mask_spec b (bits w y)
    rw [value_bits hy,bits_length] at hm
    simp only [product,ih hsmall,hm.1,hm.2,plus_spec hf,List.length_cons,he]
    congr 1
    ring

theorem product_inputs {L x y : ℕ} (hx : x<2^L) (hy : y<2^L) :
    product (2*L) y (bits L x)=(x*y,L*(30*L)) := by
  have hy' : y<2^(2*L) := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf : x*y<2^(2*L) := by
    rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_left x hy.le).trans_lt (Nat.mul_lt_mul_of_pos_right hx (by positivity))
  rw [product_spec _ _ hy' _ (by simpa only [value_bits hx] using hf),value_bits hx,bits_length]
  congr 1; ring

end Patience.Orders.Binary
