module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersPreservedCompareMachine

/-! # Actual source comparison preserving each operand stack
A true finite borrow state is carried between one-symbol read/write
instructions. Result is placed in the finite register while the two
physical words are restored. -/
@[expose] public section
namespace Patience.Orders.Query.PreservedCompareTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := PreservedCompareMachine.Config
abbrev Phase := PreservedCompareMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | left | right | saveL | saveR
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def pop (b : Bank) (p : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)

def machine : Phase → Stmt
  | .left b => pop .left (fun | none => .restoreL (!b) | some x => .right b x)
  | .right b x => pop .right (fun | none => .invalid | some y => .saveL b x y)
  | .saveL b x y => push .saveL x (.saveR (cell x y b).2 y)
  | .saveR b y => push .saveR y (.left b)
  | .restoreL b => pop .saveL (fun | none => .restoreR b | some x => .putL b x)
  | .putL b x => push .left x (.restoreL b)
  | .restoreR b => pop .saveR (fun | none => .done b | some y => .putR b y)
  | .putR b y => push .right y (.restoreR b)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .load (fun _ => none) .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .left => c.left
  | .right => c.right
  | .saveL => c.saveL
  | .saveR => c.saveR

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩

def result : Phase → Register
  | .done b => some b
  | _ => none

def halted (c : Source) : Cfg := ⟨none,result c.pc,bank c⟩

def terminal : Phase → Bool
  | .done _ | .invalid => true
  | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) :
    PreservedCompareMachine.run n c=c := by
  have eh : PreservedCompareMachine.step c=c := by
    rcases c with ⟨p,x,y,l,r⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [PreservedCompareMachine.run,eh] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c) := by
  rcases c with ⟨p,x,y,l,s⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem step_refines (c : Source) (r : Register) (h : terminal c.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (PreservedCompareMachine.step c) r') := by
  rcases c with ⟨p,x,y,l,s⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨y.head?,?_⟩
    cases y <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨l.head?,?_⟩
    cases l <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,PreservedCompareMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (PreservedCompareMachine.run n c).pc=true) :
    ∃ k≤n+1, Ticks (TM2.step machine) k (active c v) (halted (PreservedCompareMachine.run n c)) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,t⟩ := ih (PreservedCompareMachine.step c) v' h
      exact ⟨k+1,by omega,.cons e t⟩
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,by rw [e]; exact ticks_one (halting c v hc)⟩

theorem encoded_compare (w x y : ℕ) (v : Register) :
    ∃ k≤8*w+4, Ticks (TM2.step machine) k
      (active (PreservedCompareMachine.start (bits w x) (bits w y)) v)
      (halted ⟨.done (conditional w x y).1.2,bits w x,bits w y,[],[]⟩) := by
  have he := PreservedCompareMachine.physical_conditional w x y
  let c := PreservedCompareMachine.start (bits w x) (bits w y)
  have ht : terminal (PreservedCompareMachine.run (PreservedCompareMachine.price w) c).pc=true := by
    change terminal (PreservedCompareMachine.run (PreservedCompareMachine.price w)
      (PreservedCompareMachine.start (bits w x) (bits w y))).pc=true
    rw [he]; rfl
  obtain ⟨k,hk,hK⟩ := actual_execution _ c v ht
  change Ticks (TM2.step machine) k (active c v)
    (halted (PreservedCompareMachine.run (PreservedCompareMachine.price w)
      (PreservedCompareMachine.start (bits w x) (bits w y)))) at hK
  rw [he] at hK
  exact ⟨k,hk,hK⟩

end Patience.Orders.Query.PreservedCompareTM2
