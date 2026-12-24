module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersSpanPacketMachine

/-! # Source operand packet construction via actual finite stack scans
Preserves both owned inputs while producing their literal low-bit
interleave; optional widening physically emits ten high zeros. -/
@[expose] public section
namespace Patience.Orders.Query.SpanPacketTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SpanPacketMachine.Config
abbrev Phase := SpanPacketMachine.Control
abbrev Register := RecipeLengthTM2.Register

inductive Bank | left | right | saveL | saveR | reversed | packet
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def pop (b : Bank) (p : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)

def machine : Phase → Stmt
  | ⟨.left,w⟩ => pop .left (fun
      | none => ⟨.pad (if w then 10 else 0),w⟩
      | some x => ⟨.right x,w⟩)
  | ⟨.right x,w⟩ => pop .right (fun
      | none => ⟨.invalid,w⟩
      | some y => ⟨.saveL x y,w⟩)
  | ⟨.saveL x y,w⟩ => push .saveL x ⟨.saveR x y,w⟩
  | ⟨.saveR x y,w⟩ => push .saveR y ⟨.pushL x y,w⟩
  | ⟨.pushL x y,w⟩ => push .reversed x ⟨.pushR y,w⟩
  | ⟨.pushR y,w⟩ => push .reversed y ⟨.left,w⟩
  | ⟨.pad n,w⟩ =>
    if n.val=0 then jump ⟨.restoreL,w⟩ else push .reversed false ⟨.pad ⟨n.val-1,by omega⟩,w⟩
  | ⟨.restoreL,w⟩ => pop .saveL (fun
      | none => ⟨.restoreR,w⟩
      | some x => ⟨.putL x,w⟩)
  | ⟨.putL x,w⟩ => push .left x ⟨.restoreL,w⟩
  | ⟨.restoreR,w⟩ => pop .saveR (fun
      | none => ⟨.reverse,w⟩
      | some y => ⟨.putR y,w⟩)
  | ⟨.putR y,w⟩ => push .right y ⟨.restoreR,w⟩
  | ⟨.reverse,w⟩ => pop .reversed (fun
      | none => ⟨.done,w⟩
      | some x => ⟨.putPacket x,w⟩)
  | ⟨.putPacket x,w⟩ => push .packet x ⟨.reverse,w⟩
  | ⟨.done,_⟩ | ⟨.invalid,_⟩ => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .left => c.left
  | .right => c.right
  | .saveL => c.saveL
  | .saveR => c.saveR
  | .reversed => c.reversed
  | .packet => c.packet

def active (c : Source) (r : Register) : Cfg := ⟨some (SpanPacketMachine.control c),r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

def terminal : SpanPacketMachine.Phase → Bool
  | .done | .invalid => true
  | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,w⟩
  cases p with
  | pad k => by_cases h : k.val=0 <;>
    simp only [machine,h,ite_true,ite_false,push,jump,stackCalls] <;> omega
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) : SpanPacketMachine.run n c=c := by
  have e : SpanPacketMachine.step c=c := by
    rcases c with ⟨p,w,i,j,a,b,r,o⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SpanPacketMachine.run,e] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨p,w,i,j,a,b,z,o⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem step_refines (c : Source) (r : Register) (h : terminal c.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (SpanPacketMachine.step c) r') := by
  rcases c with ⟨p,w,i,j,a,b,z,o⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,SpanPacketMachine.control,TM2.step,machine,pop,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨j.head?,?_⟩
    cases j <;> simp only [active,SpanPacketMachine.control,TM2.step,machine,pop,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · rename_i k
    by_cases h0 : k.val=0
    · refine ⟨r,?_⟩
      simp only [active,SpanPacketMachine.control,TM2.step,machine,h0,ite_true,jump,TM2.stepAux,
        SpanPacketMachine.step,Option.some.injEq]
      congr 1
    · refine ⟨r,?_⟩
      simp only [active,SpanPacketMachine.control,TM2.step,machine,h0,ite_false,push,jump,
        TM2.stepAux,SpanPacketMachine.step,Option.some.injEq]
      congr
      funext k; cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,SpanPacketMachine.control,TM2.step,machine,pop,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,SpanPacketMachine.control,TM2.step,machine,pop,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨z.head?,?_⟩
    cases z <;> simp only [active,SpanPacketMachine.control,TM2.step,machine,pop,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,SpanPacketMachine.control,TM2.step,machine,jump,push,TM2.stepAux,
      SpanPacketMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (SpanPacketMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (SpanPacketMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (SpanPacketMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩

theorem encoded_packet (widen : Bool) (xs ys : List Bool) (h : xs.length=ys.length) (v : Register) :
    let p := List.replicate (if widen then 5 else 0) false
    ∃ k≤SpanPacketMachine.price widen xs.length+1, ∃ z,
      Ticks (TM2.step machine) k (active (SpanPacketMachine.start widen xs ys) v)
        (halted ⟨.done,widen,xs,ys,[],[],[],ConditionalMachine.interleave (xs++p) (ys++p)⟩ z) := by
  have e := SpanPacketMachine.packet_input widen xs ys h
  have hp : terminal (SpanPacketMachine.run (SpanPacketMachine.price widen xs.length)
      (SpanPacketMachine.start widen xs ys)).pc=true := by rw [e]; rfl
  obtain ⟨k,hk,z,ht⟩ := actual_execution _ (SpanPacketMachine.start widen xs ys) v hp
  rw [e] at ht
  exact ⟨k,hk,z,ht⟩

end Patience.Orders.Query.SpanPacketTM2
