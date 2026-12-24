module
public import Patience.OrdersBinarySubtract

/-! # Binary long division for the mixed-radix decoder
Each input wire feeds one (w+1)-bit trial-subtract and conditional selection
circuit. The quotient shift and the doubled remainder with one incoming bit
are wire reindexings; no division/modulus is used to compute the result. -/
@[expose] public section
namespace Patience.Orders.Binary

def divide (w d : ℕ) : List Bool → (ℕ × ℕ) × ℕ
  | [] => ((0,0),0)
  | b::bs =>
    let old := divide w d bs
    let t := conditional (w+1) (b.toNat+2*old.1.2) d
    ((t.1.2.toNat+2*old.1.1,t.1.1),old.2+t.2)

theorem divide_invariant (w d : ℕ) (h0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    let z := divide w d xs
    value xs = d*z.1.1+z.1.2 ∧ z.1.2<d ∧ z.2=xs.length*(17*(w+1)+1) := by
  induction xs with
  | nil => simp [divide,value,h0]
  | cons b xs ih =>
    let old := divide w d xs
    obtain ⟨hv,hr,hc⟩ := ih
    change value xs=d*old.1.1+old.1.2 at hv
    change old.1.2<d at hr
    change old.2=_ at hc
    have hb : b.toNat≤1 := by cases b <;> decide
    let u := b.toNat+2*old.1.2
    have hu : u<2*d := by dsimp [u]; omega
    have hh : u < 2^(w+1) := by rw [pow_succ']; omega
    have hl : d < 2^(w+1) := by rw [pow_succ']; omega
    dsimp only [divide,value,List.length_cons]
    change b.toNat+2*value xs = d*(((conditional (w+1) u d).1.2).toNat+2*old.1.1)+(conditional (w+1) u d).1.1 ∧
      (conditional (w+1) u d).1.1<d ∧ old.2+(conditional (w+1) u d).2=(xs.length+1)*(17*(w+1)+1)
    have hec : (xs.length+1)*(17*(w+1)+1)=xs.length*(17*(w+1)+1)+(17*(w+1)+1) := by ring
    rw [conditional_spec hh hl,hc,hec]
    by_cases he : u<d
    · simp [he,not_le.mpr he]
      dsimp [u]; rw [hv]; ring
    · have le : d≤u := by omega
      have rem := Nat.sub_add_cancel le
      simp [he,le]
      constructor
      · dsimp [u] at rem; rw [hv]; nlinarith only [rem]
      · omega

theorem divide_quot_rem (w d : ℕ) (h0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    divide w d xs=((value xs/d,value xs%d),xs.length*(17*(w+1)+1)) := by
  obtain ⟨hv,hr,hc⟩ := divide_invariant w d h0 hd xs
  cases hz : divide w d xs with
  | mk u c => cases u with
    | mk q r =>
      simp only [hz] at hv hr hc
      have he : value xs = r+d*q := by omega
      rw [he,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt hr,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,hc]

/-- The two coordinate divisions used by finProdFinEquiv are implemented
in explicit binary gate work; the original indices provide only wires. -/
def pairAddress (w x d : ℕ) := divide w d (bits w x)

theorem pairAddress_spec {w x d : ℕ} (hx : x<2^w) (h0 : 0<d) (hd : d<2^w) :
    pairAddress w x d=((x/d,x%d),w*(17*(w+1)+1)) := by
  rw [pairAddress,divide_quot_rem _ _ h0 hd,value_bits hx,bits_length]

end Patience.Orders.Binary
