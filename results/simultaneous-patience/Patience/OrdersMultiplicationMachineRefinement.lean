module
public import Patience.OrdersMultiplicationMachineRound
public import Patience.OrdersBinaryPick

/-! # Machine refinement of the existing shift-and-add arithmetic
The runtime states retain encoded words, not naturals. Numeric conversion
here is used only in the correctness postconditions. -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

theorem bits_snoc (w a : ℕ) : ∃ high, bits (w+1) a=bits w a++[high] := by
  induction w generalizing a with
  | zero => exact ⟨decide (a%2=1),rfl⟩
  | succ w ih =>
    obtain ⟨high,h⟩ := ih (a/2)
    refine ⟨high,?_⟩
    change decide (a%2=1)::bits (w+1) (a/2)=decide (a%2=1)::(bits w (a/2)++[high])
    rw [h]

theorem shifted_split (w a : ℕ) : ∃ high, false::bits w a=bits w (2*a)++[high] := by
  obtain ⟨high,h⟩ := bits_snoc w (2*a)
  have hx : decide ((2*a)%2=1)=false := by simp
  have hd : (2*a)/2=a := by omega
  exact ⟨high,by rw [←h]; simp only [bits,hx,hd]⟩

theorem mask_word (b : Bool) (xs : List Bool) :
    (mask b xs).1=xs.map (b && ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mask,gate,StateT.run,ih]

theorem round_refines (w a y : ℕ) (b : Bool) (rest : List Bool) (hy : y<2^w)
    (hs : 2*a+b.toNat*y<2^w) :
    run (roundPrice w) (digitState (b::rest) (bits w y) (bits w a)) =
      digitState rest (bits w y) (bits w (2*a+b.toNat*y)) := by
  let xs := bits w (2*a)
  let ys := bits w y
  let masked := ys.map (b && ·)
  let z := (Binary.subtract xs (masked.map (!·)) true).1
  have hx : xs.length=w := bits_length _ _
  have hm : masked.length=w := by simp [masked,ys,bits_length]
  have hy' : ys.length=w := bits_length _ _
  have hval : value masked=b.toNat*y := by
    change value ((bits w y).map (b && ·))=_
    rw [←mask_word]
    exact (mask_spec b _).1.trans (congrArg (b.toNat*·) (value_bits hy))
  have hsmall : b.toNat*y<2^w := by omega
  have hmBits : masked=bits w (b.toNat*y) :=
    ConditionalMachine.value_word_inj (hm.trans (bits_length _ _).symm) (hval.trans (value_bits hsmall).symm)
  obtain ⟨high,hShift⟩ := shifted_split w a
  have hrun := round_correct b high rest (bits w a) xs ys hShift (hx.trans hy'.symm)
  rw [hx] at hrun
  change _=digitState rest ys z at hrun
  have h1 := AdditionMachine.encoded_correct xs masked (hx.trans hm.symm)
  rw [hx] at h1
  have h2 := (AdditionMachine.io_correct w (2*a) (b.toNat*y) hs).2
  change AdditionMachine.run (5*w+2)
    (AdditionMachine.start (ConditionalMachine.interleave xs (bits w (b.toNat*y))))=_ at h2
  rw [←hmBits] at h2
  change _=(⟨.done,[],[],z⟩ : AdditionMachine.Config) at h1
  have hz := congrArg AdditionMachine.Config.output (h1.symm.trans h2)
  change z=bits w (2*a+b.toNat*y) at hz
  rw [hrun,hz]

theorem product_refines_prefix (w y : ℕ) (hy : y<2^w) (xs suffix : List Bool)
    (hf : value xs*y<2^w) :
    run (xs.length*roundPrice w)
      (digitState (xs.reverse++suffix) (bits w y) (bits w 0)) =
      digitState suffix (bits w y) (bits w (product w y xs).1) := by
  induction xs generalizing suffix with
  | nil => simp [run,product]
  | cons b xs ih =>
    have hEq : value (b::xs)*y=2*(value xs*y)+b.toNat*y := by simp [value]; ring
    rw [hEq] at hf
    have hp : value xs*y<2^w := by omega
    have he : (product w y xs).1=value xs*y := congrArg (fun x : ℕ×ℕ => x.1) (product_spec w y hy xs hp)
    have h1 := ih (b::suffix) hp
    rw [he] at h1
    have h2 := round_refines w (value xs*y) y b suffix hy hf
    have hj := join h1 h2
    have hw : (product w y (b::xs)).1=2*(value xs*y)+b.toNat*y := by
      exact (congrArg (fun x : ℕ×ℕ => x.1) (product_spec w y hy (b::xs) (hEq ▸ hf))).trans hEq
    rw [List.length_cons,Nat.succ_mul,hw]
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hj

theorem product_correct (w y : ℕ) (hy : y<2^w) (xs : List Bool) (hf : value xs*y<2^w) :
    run (xs.length*roundPrice w+1) (digitState xs.reverse (bits w y) (bits w 0)) =
      ⟨.done,[],bits w y,bits w (product w y xs).1,[],[],cleanInner⟩ := by
  have h := product_refines_prefix w y hy xs [] hf
  simp only [List.append_nil] at h
  rw [run_add,h]
  rfl

end Patience.Orders.Binary.MultiplicationMachine
