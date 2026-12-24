module
public import Patience.OrdersMultiplicationMachineTransfer

/-! # Call and return for the actual addition machine -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

open ConditionalMachine (interleave)

theorem additionBeforeHalt (xs ys : List Bool) (h : xs.length=ys.length) :
    AdditionMachine.run (5*xs.length+1) (AdditionMachine.start (interleave xs ys)) =
      ⟨.drain,[],[],(Binary.subtract xs (ys.map (!·)) true).1⟩ := by
  have before (bs out : List Bool) :
      AdditionMachine.run (2*bs.length) ⟨.drain,[],bs,out⟩=
        ⟨.drain,[],[],bs.reverse++out⟩ := by
    induction bs generalizing out with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons,show 2*(bs.length+1)=2+2*bs.length by omega,AdditionMachine.run_add]
      change AdditionMachine.run (2*bs.length) ⟨.drain,[],bs,b::out⟩=_
      simp [ih,List.reverse_cons,List.append_assoc]
  let z := Binary.subtract xs (ys.map (!·)) true
  have h' : xs.length=(ys.map (!·)).length := by simpa only [List.length_map] using h
  have hz : z.1.length=xs.length := subtract_length xs _ h' true
  rw [show 5*xs.length+1=(3*xs.length+1)+2*xs.length by omega,AdditionMachine.run_add]
  unfold AdditionMachine.start
  rw [AdditionMachine.fill xs ys h]
  change AdditionMachine.run (2*xs.length) ⟨.drain,[],z.1.reverse++[],[]⟩=_
  simpa only [List.length_reverse,hz,List.reverse_reverse,List.append_nil] using before z.1.reverse []

theorem additionTerminalRun (n : ℕ) (s : Inner) (h : s.pc=.done) :
    AdditionMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : AdditionMachine.step s=s := by simp [AdditionMachine.step,h]
    change AdditionMachine.run n (AdditionMachine.step s)=s
    rw [hs,ih]

theorem driveInner (n : ℕ) (c : Config) (h : c.pc=.inner)
    (hn : (AdditionMachine.run n c.sub).pc≠.done) :
    run n c={c with sub := AdditionMachine.run n c.sub} := by
  induction n generalizing c with
  | zero => cases c; rfl
  | succ n ih =>
    have hd : c.sub.pc≠.done := fun z => hn (by rw [additionTerminalRun _ _ z]; exact z)
    have hs : step c={c with sub := AdditionMachine.step c.sub} := by simp [step,h,hd]
    change run n (step c)=_
    rw [hs]
    exact ih _ h hn

theorem innerPhase (xs ys rest factor : List Bool) (h : xs.length=ys.length) :
    run (5*xs.length+3) ⟨.inner,rest,factor,[],[],[],AdditionMachine.start (interleave xs ys)⟩ =
      ⟨.payloadRead,rest,factor,[],[],[],
        {cleanInner with output := (Binary.subtract xs (ys.map (!·)) true).1}⟩ := by
  let s := AdditionMachine.start (interleave xs ys)
  let c : Config := ⟨.inner,rest,factor,[],[],[],s⟩
  have hb : AdditionMachine.run (5*xs.length+1) c.sub =
      ⟨.drain,[],[],(Binary.subtract xs (ys.map (!·)) true).1⟩ := additionBeforeHalt xs ys h
  have hnd : (AdditionMachine.run (5*xs.length+1) c.sub).pc≠.done := by rw [hb]; simp
  change run (5*xs.length+3) c=_
  rw [show 5*xs.length+3=(5*xs.length+1)+2 by omega,run_add,driveInner _ c rfl hnd,hb]
  rfl

end Patience.Orders.Binary.MultiplicationMachine
