module
public import Patience.OrdersPaleyAddressDecodeSeed

/-! # Bit-stack composition of one divide-by-three digit and its successor -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAddressDecodeMachine

open Patience.Orders.Binary
open Patience.Orders.FieldSearch

private theorem division_stutter (q : DivisionMachine.Config) (h : q.pc=.done) (n : ℕ) :
    DivisionMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [DivisionMachine.run,DivisionMachine.step,h,ih]

theorem run_divide (n : ℕ) (c : Config) (z : DivisionMachine.Config)
    (hp : c.phase=.divide) (h : DivisionMachine.run n c.div=z) :
    ∃ k≤n, run k c={c with div := z} := by
  induction n generalizing c with
  | zero =>
    change c.div=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.div.pc=.done
    · rw [division_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let nc := {c with div := DivisionMachine.step c.div}
      have es : step c=nc := by simp [step,hp,q,nc]
      obtain ⟨j,hj,hj'⟩ := ih nc hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es]
      exact hj'

def putRemainder (c : Config) (xs : List Bool) : Config :=
  {c with div := {c.div with remainder := xs}}

def putQuotient (c : Config) (xs : List Bool) : Config :=
  {c with div := {c.div with quotient := xs}}

def putDividend (c : Config) (xs : List Bool) : Config :=
  {c with div := {c.div with dividend := xs}}

theorem pop_remainder (xs : List Bool) (c : Config) (d : K) :
    run (xs.length+1) {putRemainder c xs with phase := .clearRem d} =
      {putRemainder c [] with phase := .pushTrit d} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {putRemainder c xs with phase := .clearRem d}=_
    exact ih

theorem reverse_quotient (xs : List Bool) (c : Config) :
    run (2*xs.length+1) {putQuotient c xs with phase := .reverseQ} =
      {putDividend (putQuotient c []) (xs.reverse++c.div.dividend) with
        phase := .next
        div := {(putDividend (putQuotient c []) (xs.reverse++c.div.dividend)).div with pc := .initRead}} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1)
      {putQuotient (putDividend c (x::c.div.dividend)) xs with phase := .reverseQ}=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc,putQuotient,putDividend]

theorem reverse_output (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .reverseOut,work := xs} =
      {c with phase := .done true,work := [],out := xs.reverse++c.out} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1)
      {c with phase := .reverseOut,work := xs,out := x::c.out}=_
    rw [ih {c with out := x::c.out}]
    simp [List.reverse_cons,List.append_assoc]

/-- The two low output bits of a remainder below three select one trit.
All further remainder bits are still present and are popped separately. -/
theorem remainder_low_high {w r : ℕ} (hw : 0<w) (hr : r<3) (c : Config) :
    run 2 {putRemainder c (bits (w+1) r) with phase := .low} =
      {putRemainder c (List.replicate (w-1) false) with phase := .clearRem (r:K)} := by
  cases w with
  | zero => omega
  | succ w =>
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with he|he|he <;>
      subst r <;> simp [run,step,putRemainder,bits,DivisionMachine.bits_zero]

def digitPrice (w : ℕ) : ℕ := DivisionMachine.divisionPrice (w+1) w+3*w+6

/-- One exact quotient/remainder cycle of the existing digits3,
including physical divider initialization, result-bit drains, trit
placement and quotient reversal. -/
theorem one_digit {w n : ℕ} (hw : 3<2^w) (hn : n<2^w)
    (count : List Unit) (work out : List K) :
    ∃ k≤digitPrice w,
      run k (ready (bits w n).reverse (bits (w+1) 3) (()::count) work out) =
      ready (bits w (n/3)).reverse (bits (w+1) 3) count (((n%3 : ℕ) : K)::work) out := by
  have hwp : 0<w := by by_contra! h; interval_cases w; simp at hw
  let ds := bits (w+1) 3
  let bs := bits w n
  let q := bits w (n/3)
  let r := bits (w+1) (n%3)
  let c := ready bs.reverse ds (()::count) work out
  let c1 := {c with phase := .divide,count := count}
  have e1 : run 1 c=c1 := rfl
  let z : DivisionMachine.Config := ⟨.done,[],ds,q,r,[],[],DivisionMachine.cleanInner⟩
  have ez := DivisionMachine.quotient_remainder_input_correct w 3 (by decide) hw bs
  simp only [bs,bits_length,value_bits hn] at ez
  obtain ⟨j,hj,ej⟩ := run_divide (DivisionMachine.divisionPrice (w+1) w) c1 z rfl ez
  let c2 := {c1 with div := z}
  let c3 := {c2 with phase := .low}
  have e3 : run 1 c2=c3 := rfl
  let c4 := {putRemainder c2 (List.replicate (w-1) false) with phase := .clearRem ((n%3 : ℕ) : K)}
  have e4 : run 2 c3=c4 := remainder_low_high (w:=w) (r:=n%3) hwp (Nat.mod_lt _ (by decide)) c2
  let c5 := {putRemainder c2 [] with phase := .pushTrit ((n%3 : ℕ) : K)}
  have e5 : run w c4=c5 := by
    have e := pop_remainder (List.replicate (w-1) false) c2 ((n%3 : ℕ) : K)
    rw [List.length_replicate,show w-1+1=w by omega] at e
    exact e
  let c6 := {putRemainder c2 [] with phase := .reverseQ,work := ((n%3 : ℕ) : K)::work}
  have e6 : run 1 c5=c6 := rfl
  have e7 : run (2*w+1) c6=ready q.reverse ds count (((n%3 : ℕ) : K)::work) out := by
    let base := {putRemainder c2 [] with work := ((n%3 : ℕ) : K)::work}
    have e := reverse_quotient q base
    have hl : q.length=w := bits_length ..
    have hz : base.div.dividend=[] := rfl
    rw [hl,hz,List.append_nil] at e
    exact e
  refine ⟨1+j+1+2+w+1+(2*w+1),by unfold digitPrice; omega,?_⟩
  change run (1+j+1+2+w+1+(2*w+1)) c=_
  rw [run_add (1+j+1+2+w+1) (2*w+1),run_add (1+j+1+2+w) 1,
    run_add (1+j+1+2) w,run_add (1+j+1) 2,run_add (1+j) 1,run_add 1 j,e1,ej]
  change run (2*w+1) (run 1 (run w (run 2 (run 1 c2))))=_
  rw [e3,e4,e5,e6,e7]

end Patience.Orders.Query.PaleyAddressDecodeMachine
