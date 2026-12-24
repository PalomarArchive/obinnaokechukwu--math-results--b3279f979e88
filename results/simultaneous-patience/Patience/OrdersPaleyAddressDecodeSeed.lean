module
public import Patience.OrdersPaleyAddressDecodeMachine

/-! # Physical finSuccEquiv predecessor and distinguished infinity -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAddressDecodeMachine

open Patience.Orders.Binary

def predState (borrow : Bool) (xs : List Bool) (count : List Unit) (dividend divisor : List Bool) : Config :=
  ⟨.pred borrow,xs,count,DivisionMachine.start dividend divisor,[],[]⟩

theorem predecessor_scan (xs : List Bool) (count : List Unit) (dv ds : List Bool) (b : Bool) :
    let z := subtract xs (List.replicate xs.length false) b
    run (3*xs.length) (predState b xs count dv ds) =
      predState z.2 [] count (z.1.reverse++dv) (List.replicate xs.length false++ds) := by
  induction xs generalizing dv ds b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)=3+3*xs.length by omega,run_add]
    let c := cell x false b
    change run (3*xs.length) (predState c.2 xs count (c.1::dv) (false::ds))=_
    rw [ih]
    have e : List.replicate xs.length false++false::ds=List.replicate (xs.length+1) false++ds := by
      conv_rhs => rw [List.replicate_add]
      simp
    rw [←e]
    simp only [List.replicate_succ,subtract,c,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem subtract_one_word {w n : ℕ} (hn : n<2^w) :
    let z := subtract (bits w n) (List.replicate w false) true
    z.2=decide (n=0) ∧ (0<n → z.1=bits w (n-1)) := by
  let xs := bits w n
  let ys := List.replicate w false
  let z := subtract xs ys true
  have hlx : xs.length=w := bits_length _ _
  have hh : xs.length=ys.length := by simp [hlx,ys]
  have hly : value ys=0 := by
    rw [show ys=bits w 0 from (DivisionMachine.bits_zero _).symm]
    exact value_bits (by positivity)
  have hl : z.1.length=w := (subtract_length xs ys hh true).trans hlx
  have hv := value_lt z.1
  rw [hl] at hv
  have e := subtract_spec xs ys hh true
  change value xs+2^xs.length*z.2.toNat=value ys+true.toNat+value z.1 at e
  rw [show value xs=n from value_bits hn,hly,hlx] at e
  change z.2=decide (n=0) ∧ _
  cases hb : z.2 with
  | false =>
    simp only [hb,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] at e
    have hp : n≠0 := by omega
    refine ⟨by simp [hp],?_⟩
    intro _
    have hfit : n-1<2^w := (Nat.sub_le _ _).trans_lt hn
    exact ConditionalMachine.value_word_inj (hl.trans (bits_length ..).symm)
      (by change value z.1=value (bits w (n-1)); rw [value_bits hfit]; omega)
  | true =>
    simp only [hb,Bool.toNat_true,Nat.mul_one,Nat.zero_add] at e
    have hz : n=0 := by omega
    exact ⟨by simp [hz],by omega⟩

theorem bits_three {w : ℕ} (hw : 0<w) :
    bits (w+1) 3=true::true::List.replicate (w-1) false := by
  cases w with
  | zero => omega
  | succ w => simp [bits,DivisionMachine.bits_zero]

theorem seed_positive {w n : ℕ} (hw : 0<w) (hn : n<2^w) (hp : 0<n) (count : List Unit) :
    run (3*w+4) (start (bits w n) count) =
      ready (bits w (n-1)).reverse (bits (w+1) 3) count [] [] := by
  let z := subtract (bits w n) (List.replicate w false) true
  have hz := subtract_one_word hn
  have flag : z.2=false := by simpa [z,show n≠0 by omega] using hz.1
  have dig : z.1=bits w (n-1) := hz.2 hp
  have e := predecessor_scan (bits w n) count [] [] true
  simp only [bits_length,List.append_nil] at e
  change run (3*w) (start (bits w n) count)=predState z.2 [] count z.1.reverse (List.replicate w false) at e
  rw [run_add (3*w) 4,e,flag,dig,bits_three hw]
  cases w with
  | zero => omega
  | succ w => rfl

def infinityFrame : Config := ⟨.done false,[],[],DivisionMachine.start [] [],[],[]⟩

theorem clear_inf_dividend (xs ys : List Bool) (count : List Unit) :
    run (xs.length+1) ⟨.clearInfDividend,[],count,DivisionMachine.start xs ys,[],[]⟩ =
      ⟨.clearInfDivisor,[],count,DivisionMachine.start [] ys,[],[]⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) ⟨.clearInfDividend,[],count,DivisionMachine.start xs ys,[],[]⟩=_
    exact ih

theorem clear_inf_divisor (xs : List Bool) (count : List Unit) :
    run (xs.length+1) ⟨.clearInfDivisor,[],count,DivisionMachine.start [] xs,[],[]⟩ =
      ⟨.clearInfCount,[],count,DivisionMachine.start [] [],[],[]⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) ⟨.clearInfDivisor,[],count,DivisionMachine.start [] xs,[],[]⟩=_
    exact ih

theorem clear_inf_count (xs : List Unit) :
    run (xs.length+1) ⟨.clearInfCount,[],xs,DivisionMachine.start [] [],[],[]⟩ =
      infinityFrame := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) ⟨.clearInfCount,[],xs,DivisionMachine.start [] [],[],[]⟩=_
    exact ih

theorem seed_infinity (w : ℕ) (xs : List Unit) :
    run (5*w+xs.length+4) (start (bits w 0) xs)=infinityFrame := by
  let z := subtract (bits w 0) (List.replicate w false) true
  have hz := subtract_one_word (n:=0) (w:=w) (by positivity)
  have flag : z.2=true := by simpa [z] using hz.1
  have e := predecessor_scan (bits w 0) xs [] [] true
  simp only [bits_length,List.append_nil] at e
  change run (3*w) (start (bits w 0) xs)=predState z.2 [] xs z.1.reverse (List.replicate w false) at e
  rw [flag] at e
  have hl : z.1.reverse.length=w := by
    rw [List.length_reverse]
    exact (subtract_length _ _ (by simp [bits_length]) true).trans (bits_length ..)
  have ed := clear_inf_dividend z.1.reverse (List.replicate w false) xs
  have es := clear_inf_divisor (List.replicate w false) xs
  rw [hl] at ed
  rw [List.length_replicate] at es
  rw [show 5*w+xs.length+4=3*w+1+(w+1)+(w+1)+(xs.length+1) by omega,
    run_add (3*w+1+(w+1)+(w+1)) (xs.length+1),run_add (3*w+1+(w+1)) (w+1),
    run_add (3*w+1) (w+1),run_add (3*w) 1,e]
  change run (xs.length+1) (run (w+1) (run (w+1)
    ⟨.clearInfDividend,[],xs,DivisionMachine.start z.1.reverse (List.replicate w false),[],[]⟩))=_
  rw [ed,es,clear_inf_count]

end Patience.Orders.Query.PaleyAddressDecodeMachine
