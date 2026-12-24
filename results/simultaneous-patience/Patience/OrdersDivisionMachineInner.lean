module
public import Patience.OrdersDivisionMachineTransfer

/-! # Call and return for the checked conditional bit-stack subroutine -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

open ConditionalMachine (interleave)

/-- The conditional program has restored the payload exactly one transition
before pushing its leading comparison flag. This makes the return safe:
the caller does not leave the inner phase before the flag exists. -/
theorem conditionalBeforeFlag (xs ds : List Bool) (h : xs.length=ds.length) :
    ConditionalMachine.run (7*xs.length+2) (ConditionalMachine.start (interleave xs ds)) =
      let z := Binary.subtract xs ds false
      ⟨.emit z.2,[],[],[],if z.2 then xs else z.1⟩ := by
  have before (us vs : List Bool) (hv : us.length=vs.length) (b : Bool) (out : List Bool) :
      ConditionalMachine.run (3*us.length+1) ⟨.takeOriginal b,[],us,vs,out⟩ =
        ⟨.emit b,[],[],[],(if b then us.reverse else vs.reverse)++out⟩ := by
    induction us generalizing vs out with
    | nil =>
      cases vs with
      | nil => cases b <;> rfl
      | cons d ds => simp at hv
    | cons u us ih =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hv
        rw [List.length_cons,show 3*(us.length+1)+1=3+(3*us.length+1) by omega,
          ConditionalMachine.run_add]
        change ConditionalMachine.run (3*us.length+1)
          ⟨.takeOriginal b,[],us,vs,(if b then u else v)::out⟩=_
        rw [ih vs hv]
        cases b <;> simp [List.reverse_cons,List.append_assoc]
  let z := Binary.subtract xs ds false
  have hl : z.1.length=xs.length := subtract_length xs ds h false
  have hr : xs.reverse.length=z.1.reverse.length := by simp [hl]
  rw [show 7*xs.length+2=(4*xs.length+1)+(3*xs.length+1) by omega,ConditionalMachine.run_add]
  unfold ConditionalMachine.start
  rw [ConditionalMachine.forward xs ds h]
  change ConditionalMachine.run (3*xs.length+1)
    ⟨.takeOriginal z.2,[],xs.reverse++[],z.1.reverse++[],[]⟩=_
  simp only [List.append_nil]
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    (before xs.reverse z.1.reverse hr z.2 [])

theorem innerTerminalRun (n : ℕ) (s : Inner) (h : s.pc=.done) :
    ConditionalMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : ConditionalMachine.step s=s := by simp [ConditionalMachine.step,h]
    change ConditionalMachine.run n (ConditionalMachine.step s)=s
    rw [hs,ih]

theorem driveInner (n : ℕ) (c : Config) (h : c.pc=.inner)
    (hn : (ConditionalMachine.run n c.sub).pc≠.done) :
    run n c={c with sub := ConditionalMachine.run n c.sub} := by
  induction n generalizing c with
  | zero => cases c; rfl
  | succ n ih =>
    have hd : c.sub.pc≠.done := fun z => hn (by rw [innerTerminalRun _ _ z]; exact z)
    have hs : step c={c with sub := ConditionalMachine.step c.sub} := by simp [step,h,hd]
    change run n (step c)=_
    rw [hs]
    exact ih _ h hn

theorem innerPhase (xs ds rest divisor q : List Bool) (h : xs.length=ds.length) :
    run (7*xs.length+4) ⟨.inner,rest,divisor,q,[],[],[],ConditionalMachine.start (interleave xs ds)⟩ =
      let z := Binary.subtract xs ds false
      ⟨.readFlag,rest,divisor,q,[],[],[],{cleanInner with output := (!z.2)::(if z.2 then xs else z.1)}⟩ := by
  let start := ConditionalMachine.start (interleave xs ds)
  let c : Config := ⟨.inner,rest,divisor,q,[],[],[],start⟩
  let z := Binary.subtract xs ds false
  have hb : ConditionalMachine.run (7*xs.length+2) c.sub =
      ⟨.emit z.2,[],[],[],if z.2 then xs else z.1⟩ := conditionalBeforeFlag xs ds h
  have hnd : (ConditionalMachine.run (7*xs.length+2) c.sub).pc≠.done := by rw [hb]; simp
  change run (7*xs.length+4) c=_
  rw [show 7*xs.length+4=(7*xs.length+2)+2 by omega,run_add,driveInner _ c rfl hnd,hb]
  rfl

end Patience.Orders.Binary.DivisionMachine
