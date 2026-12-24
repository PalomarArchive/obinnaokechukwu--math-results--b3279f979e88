module
public import Patience.OrdersDivisionMachineRound

/-! # Physical long division refines the existing recursive divide
Input ABI: the dividend stack is high-to-low, the divisor is a zero-extended
low-to-high word, and the initial remainder stack is a zero word of that
same width. The machine restores the divisor and leaves separate quotient
and remainder stacks. The theorem includes all per-column bit transfers. -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

private theorem appendValue (xs ys : List Bool) :
    value (xs++ys)=value xs+2^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons b bs ih =>
    simp only [List.cons_append,value,List.length_cons,ih,pow_succ]
    ring

theorem zeroExtend (w r : ℕ) (hr : r<2^w) :
    bits (w+1) r=bits w r++[false] := by
  have hr' : r<2^(w+1) := by
    rw [pow_succ]
    omega
  apply ConditionalMachine.value_word_inj
  · simp [bits_length]
  · simp [appendValue,value_bits hr',value_bits hr,value]

theorem shiftedWord (w r : ℕ) (b : Bool) (hr : r<2^w) :
    b::bits w r=bits (w+1) (b.toNat+2*r) := by
  have hb : b.toNat≤1 := by cases b <;> decide
  have he : b.toNat+2*r<2^(w+1) := by rw [pow_succ]; omega
  apply ConditionalMachine.value_word_inj
  · simp [bits_length]
  · simp [value,value_bits hr,value_bits he]

theorem pushQuotientBit (w q : ℕ) (b : Bool) :
    b::bits w q=bits (w+1) (b.toNat+2*q) := by
  have ht : b.toNat≤1 := by cases b <;> decide
  have hd : (b.toNat+2*q)/2=q := by omega
  have hh : decide ((b.toNat+2*q)%2=1)=b := by cases b <;> simp
  simp only [bits,hd,hh]

theorem round_refines (w d r : ℕ) (b : Bool) (rest q : List Bool) (hd : d<2^w) (hr : r<2^w) :
    let c := conditional (w+1) (b.toNat+2*r) d
    run (roundPrice (w+1)) (digitState (b::rest) (bits (w+1) d) q (bits (w+1) r)) =
      digitState rest (bits (w+1) d) (c.1.2::q) (bits (w+1) c.1.1) := by
  intro c
  let xs := b::bits w r
  let ds := bits (w+1) d
  let z := Binary.subtract xs ds false
  let picked := if z.2 then xs else z.1
  have hw : xs.length=w+1 := by simp [xs,bits_length]
  have hds : ds.length=w+1 := bits_length _ _
  have he : xs=bits (w+1) (b.toNat+2*r) := shiftedWord w r b hr
  have hb : b.toNat≤1 := by cases b <;> decide
  have hu : b.toNat+2*r<2^(w+1) := by rw [pow_succ]; omega
  have hd' : d<2^(w+1) := by rw [pow_succ]; omega
  have hz : (!z.2)::picked=c.1.2::bits (w+1) c.1.1 := by
    have h1 := ConditionalMachine.encoded_correct xs ds (hw.trans hds.symm)
    rw [hw] at h1
    have h2 := (ConditionalMachine.io_correct (w+1) (b.toNat+2*r) d hu hd').2
    change ConditionalMachine.run (7*(w+1)+3) (ConditionalMachine.start
      (ConditionalMachine.interleave (bits (w+1) (b.toNat+2*r)) ds))=_
      at h2
    rw [←he] at h2
    change _=(⟨.done,[],[],[],(!z.2)::picked⟩ : ConditionalMachine.Config) at h1
    change _=(⟨.done,[],[],[],decide (d≤b.toNat+2*r)::
      bits (w+1) (if b.toNat+2*r<d then b.toNat+2*r else b.toNat+2*r-d)⟩ : ConditionalMachine.Config) at h2
    have h3 := congrArg ConditionalMachine.Config.output (h1.symm.trans h2)
    unfold c
    rw [conditional_spec hu hd']
    exact h3
  have ho := round_correct b false rest q (bits w r) ds (hw.trans hds.symm)
  change run (roundPrice xs.length) _=digitState rest ds ((!z.2)::q) picked at ho
  rw [hw] at ho
  rw [zeroExtend w r hr]
  obtain ⟨hf,hp⟩ := List.cons.inj hz
  rw [ho,hf,hp]

theorem divide_refines_prefix (w d : ℕ) (hd0 : 0<d) (hd : d<2^w)
    (xs suffix q : List Bool) :
    let y := divide w d xs
    run (xs.length*roundPrice (w+1))
      (digitState (xs.reverse++suffix) (bits (w+1) d) q (bits (w+1) 0)) =
      digitState suffix (bits (w+1) d) (bits xs.length y.1.1++q) (bits (w+1) y.1.2) := by
  induction xs generalizing suffix with
  | nil => simp [run,divide,bits]
  | cons b xs ih =>
    let old := divide w d xs
    let u := conditional (w+1) (b.toNat+2*old.1.2) d
    have hr : old.1.2<2^w := (divide_invariant w d hd0 hd xs).2.1.trans hd
    have h1 := ih (b::suffix)
    have h2 := round_refines w d old.1.2 b suffix (bits xs.length old.1.1++q) hd hr
    have hj := join h1 h2
    simp only [List.length_cons,Nat.succ_mul]
    change run (xs.length*roundPrice (w+1)+roundPrice (w+1))
      (digitState ((b::xs).reverse++suffix) (bits (w+1) d) q (bits (w+1) 0)) =
      digitState suffix (bits (w+1) d)
        (bits (xs.length+1) (u.1.2.toNat+2*old.1.1)++q) (bits (w+1) u.1.1)
    rw [←pushQuotientBit xs.length old.1.1 u.1.2]
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hj

/-- Direct total-cost refinement for the existing division routine, in
at most n times (22(w+1)+15) plus one bit-stack transitions. -/
theorem divide_correct (w d : ℕ) (hd0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    let y := divide w d xs
    run (xs.length*roundPrice (w+1)+1)
      (digitState xs.reverse (bits (w+1) d) [] (bits (w+1) 0)) =
      ⟨.done,[],bits (w+1) d,bits xs.length y.1.1,bits (w+1) y.1.2,[],[],cleanInner⟩ := by
  obtain h := divide_refines_prefix w d hd0 hd xs [] []
  simp only [List.append_nil] at h
  rw [run_add,h]
  rfl

theorem quotient_remainder_correct (w d : ℕ) (hd0 : 0<d) (hd : d<2^w) (xs : List Bool) :
    run (xs.length*roundPrice (w+1)+1)
      (digitState xs.reverse (bits (w+1) d) [] (bits (w+1) 0)) =
      ⟨.done,[],bits (w+1) d,bits xs.length (value xs/d),bits (w+1) (value xs%d),[],[],cleanInner⟩ := by
  simpa only [divide_quot_rem w d hd0 hd] using divide_correct w d hd0 hd xs

end Patience.Orders.Binary.DivisionMachine
