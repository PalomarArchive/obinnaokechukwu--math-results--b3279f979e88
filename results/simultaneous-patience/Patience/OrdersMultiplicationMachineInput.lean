module
public import Patience.OrdersMultiplicationMachineRefinement

/-! # Initialize the accumulator physically and run from only operand stacks
The factor scan creates one zero bit per factor bit. The second scan
restores the original factor. No extra workspace wires are preloaded. -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

theorem initScan (xs rest save zeros : List Bool) :
    run (3*xs.length+1) ⟨.initRead,rest,xs,zeros,save,[],cleanInner⟩ =
      ⟨.initRestoreRead,rest,[],List.replicate xs.length false++zeros,xs.reverse++save,[],cleanInner⟩ := by
  induction xs generalizing save zeros with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.initRead,rest,xs,false::zeros,x::save,[],cleanInner⟩=_
    rw [ih]
    rw [List.replicate_succ']
    simp [List.reverse_cons,List.append_assoc]

theorem initRestore (xs rest ds zeros : List Bool) :
    run (2*xs.length+1) ⟨.initRestoreRead,rest,ds,zeros,xs,[],cleanInner⟩ =
      digitState rest (xs.reverse++ds) zeros := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.initRestoreRead,rest,x::ds,zeros,xs,[],cleanInner⟩=_
    rw [ih]
    simp [digitState,List.reverse_cons,List.append_assoc]

theorem start_refines (multiplier factor : List Bool) :
    run (5*factor.length+2) (start multiplier factor) =
      digitState multiplier factor (List.replicate factor.length false) := by
  have hs : run (3*factor.length+1) (start multiplier factor) =
      ⟨.initRestoreRead,multiplier,[],List.replicate factor.length false,factor.reverse,[],cleanInner⟩ := by
    simpa only [start,List.append_nil] using initScan factor multiplier [] []
  have ht : run (2*factor.length+1)
      ⟨.initRestoreRead,multiplier,[],List.replicate factor.length false,factor.reverse,[],cleanInner⟩ =
      digitState multiplier factor (List.replicate factor.length false) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
      initRestore factor.reverse multiplier [] (List.replicate factor.length false)
  rw [show 5*factor.length+2=(3*factor.length+1)+(2*factor.length+1) by omega]
  exact join hs ht

theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

def productPrice (w n : ℕ) := 5*w+2+(n*roundPrice w+1)

theorem sameWidth_price (w : ℕ) : productPrice w w=20*w^2+17*w+3 := by
  unfold productPrice roundPrice
  ring

/-- Start with only the two encoded operand stacks. All zero initialization,
masking, shifts, transfers, and addition calls are real transitions. -/
theorem product_input_correct (w y : ℕ) (hy : y<2^w) (xs : List Bool) (hf : value xs*y<2^w) :
    run (productPrice w xs.length) (start xs.reverse (bits w y)) =
      ⟨.done,[],bits w y,bits w (product w y xs).1,[],[],cleanInner⟩ := by
  have hs := start_refines xs.reverse (bits w y)
  rw [bits_length,←bits_zero] at hs
  unfold productPrice
  exact join hs (product_correct w y hy xs hf)

theorem mulW_input_correct (w x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hf : x*y<2^w) :
    run (productPrice w w) (start (bits w x).reverse (bits w y)) =
      ⟨.done,[],bits w y,bits w (mulW w x y).1,[],[],cleanInner⟩ := by
  simpa only [bits_length,mulW] using product_input_correct w y hy (bits w x)
    (by rw [value_bits hx]; exact hf)

theorem mulW_input_value (w x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hf : x*y<2^w) :
    run (productPrice w w) (start (bits w x).reverse (bits w y)) =
      ⟨.done,[],bits w y,bits w (x*y),[],[],cleanInner⟩ := by
  simpa only [mulW_spec hx hy hf] using mulW_input_correct w x y hx hy hf

end Patience.Orders.Binary.MultiplicationMachine
