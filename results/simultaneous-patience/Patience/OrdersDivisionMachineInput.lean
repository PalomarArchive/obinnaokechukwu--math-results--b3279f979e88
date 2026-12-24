module
public import Patience.OrdersDivisionMachineRefinement

/-! # Initialize the remainder physically and run from only operand stacks
The divisor scan creates one zero bit per divisor bit. The second scan
restores the original divisor. No extra workspace wires are preloaded. -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

theorem initScan (xs rest save zeros : List Bool) :
    run (3*xs.length+1) ⟨.initRead,rest,xs,[],zeros,save,[],cleanInner⟩ =
      ⟨.initRestoreRead,rest,[],[],List.replicate xs.length false++zeros,xs.reverse++save,[],cleanInner⟩ := by
  induction xs generalizing save zeros with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.initRead,rest,xs,[],false::zeros,x::save,[],cleanInner⟩=_
    rw [ih]
    rw [List.replicate_succ']
    simp [List.reverse_cons,List.append_assoc]

theorem initRestore (xs rest ds zeros : List Bool) :
    run (2*xs.length+1) ⟨.initRestoreRead,rest,ds,[],zeros,xs,[],cleanInner⟩ =
      digitState rest (xs.reverse++ds) [] zeros := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.initRestoreRead,rest,x::ds,[],zeros,xs,[],cleanInner⟩=_
    rw [ih]
    simp [digitState,List.reverse_cons,List.append_assoc]

theorem start_refines (dividend divisor : List Bool) :
    run (5*divisor.length+2) (start dividend divisor) =
      digitState dividend divisor [] (List.replicate divisor.length false) := by
  have hs : run (3*divisor.length+1) (start dividend divisor) =
      ⟨.initRestoreRead,dividend,[],[],List.replicate divisor.length false,divisor.reverse,[],cleanInner⟩ := by
    simpa only [start,List.append_nil] using initScan divisor dividend [] []
  have ht : run (2*divisor.length+1)
      ⟨.initRestoreRead,dividend,[],[],List.replicate divisor.length false,divisor.reverse,[],cleanInner⟩ =
      digitState dividend divisor [] (List.replicate divisor.length false) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
      initRestore divisor.reverse dividend [] (List.replicate divisor.length false)
  rw [show 5*divisor.length+2=(3*divisor.length+1)+(2*divisor.length+1) by omega]
  exact join hs ht

theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

def divisionPrice (ell n : ℕ) :=
  5*ell+2+(n*roundPrice ell+1)

theorem sameWidth_price (w : ℕ) : divisionPrice (w+1) w=22*w^2+42*w+8 := by
  unfold divisionPrice roundPrice
  ring

/-- Starting only with encoded dividend and divisor, the machine computes
the exact original divide operation and restores the divisor. Its time
bound charges every initialization, movement and inner step. -/
theorem divide_input_correct (w d : ℕ) (hd0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    let y := divide w d xs
    run (divisionPrice (w+1) xs.length) (start xs.reverse (bits (w+1) d)) =
      ⟨.done,[],bits (w+1) d,bits xs.length y.1.1,bits (w+1) y.1.2,[],[],cleanInner⟩ := by
  have hs := start_refines xs.reverse (bits (w+1) d)
  rw [bits_length,←bits_zero] at hs
  unfold divisionPrice
  exact join hs (divide_correct w d hd0 hd xs)

theorem quotient_remainder_input_correct (w d : ℕ) (hd0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    run (divisionPrice (w+1) xs.length) (start xs.reverse (bits (w+1) d)) =
      ⟨.done,[],bits (w+1) d,bits xs.length (value xs/d),bits (w+1) (value xs%d),[],[],cleanInner⟩ := by
  simpa only [divide_quot_rem w d hd0 hd] using divide_input_correct w d hd0 hd xs

/-- Direct refinement of the exact mixed-radix address subroutine:
w dividend bits and w+1 divisor bits, preserving the divisor. -/
theorem pairAddress_input_correct (w x d : ℕ) (hd0 : 0<d) (hd : d<2^w) :
    let y := pairAddress w x d
    run (divisionPrice (w+1) w) (start (bits w x).reverse (bits (w+1) d)) =
      ⟨.done,[],bits (w+1) d,bits w y.1.1,bits (w+1) y.1.2,[],[],cleanInner⟩ := by
  simpa only [pairAddress,bits_length] using divide_input_correct w d hd0 hd (bits w x)

/-- Decoded quotient and remainder, with no truncation for fitting inputs. -/
theorem pairAddress_input_values (w x d : ℕ) (hx : x<2^w) (hd0 : 0<d) (hd : d<2^w) :
    let c := run (divisionPrice (w+1) w) (start (bits w x).reverse (bits (w+1) d))
    value c.quotient=x/d ∧ value c.remainder=x%d := by
  intro c
  have hc : c=⟨.done,[],bits (w+1) d,bits w (pairAddress w x d).1.1,
      bits (w+1) (pairAddress w x d).1.2,[],[],cleanInner⟩ := pairAddress_input_correct w x d hd0 hd
  have hq : x/d<2^w := (Nat.div_le_self ..).trans_lt hx
  have hr : x%d<2^(w+1) := by
    rw [pow_succ]
    have hm := Nat.mod_lt x hd0
    omega
  rw [hc,pairAddress_spec hx hd0 hd]
  exact ⟨value_bits hq,value_bits hr⟩

end Patience.Orders.Binary.DivisionMachine
