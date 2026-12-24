module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersCapWidthMachines

/-! # Literal standard widening and physical width tape
Read original source bits into stack scratch and emit exact finite padding.
Return the widened word plus the actual unary widened width. -/
@[expose] public section
namespace Patience.Orders.Query.CapWidthTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := CapWidthMachine.Config
abbrev Phase := CapWidthMachine.Phase × Fin 4
abbrev Register := RecipeLengthTM2.Register

inductive Bank | source | scratch | output | count
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .count => Unit
  | _ => Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .count => inferInstanceAs (Fintype Unit)
  | .source | .scratch | .output => inferInstanceAs (Fintype Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | ⟨.scan,b⟩ => .pop .source (fun _ x => x) (.goto (fun
      | none => ⟨.pad b,b⟩
      | some x => ⟨.save x,b⟩))
  | ⟨.save x,b⟩ => .push .scratch (fun _ => x) (jump ⟨.count,b⟩)
  | ⟨.count,b⟩ => .push .count (fun _ => ()) (jump ⟨.scan,b⟩)
  | ⟨.pad k,b⟩ => if k.val=0 then jump ⟨.restore,b⟩ else
      .push .output (fun _ => false) (jump ⟨.padCount ⟨k.val-1,by omega⟩,b⟩)
  | ⟨.padCount k,b⟩ => .push .count (fun _ => ()) (jump ⟨.pad k,b⟩)
  | ⟨.restore,b⟩ => .pop .scratch (fun _ x => x) (.goto (fun
      | none => ⟨.done,b⟩
      | some x => ⟨.put x,b⟩))
  | ⟨.put x,b⟩ => .push .output (fun _ => x) (jump ⟨.restore,b⟩)
  | ⟨.done,_⟩ => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .source => c.source
  | .scratch => c.scratch
  | .output => c.out
  | .count => c.count

def active (c : Source) (r : Register) : Cfg := ⟨some (c.pc,c.bump),r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,b⟩
  cases p with
  | pad k => by_cases h : k.val=0 <;> simp only [machine,h,ite_true,ite_false,jump,stackCalls] <;> omega
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : CapWidthMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [CapWidthMachine.run,CapWidthMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (CapWidthMachine.step c) r') := by
  rcases c with ⟨p,b,i,s,o,n⟩
  cases p
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · rename_i k
    by_cases h0 : k.val=0
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,h0,ite_true,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
      congr 1
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,h0,ite_false,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapWidthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (CapWidthMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (CapWidthMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (CapWidthMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_width (k : Fin 4) (xs : List Bool) (v : Register) :
    ∃ n≤5*xs.length+2*k.val+4, ∃ z,
      Ticks (TM2.step machine) n (active (CapWidthMachine.start k xs) v)
        (halted ⟨.done,k,[],[],xs++List.replicate k.val false,List.replicate (xs.length+k.val) ()⟩ z) := by
  have h := CapWidthMachine.input k xs
  have hd : (CapWidthMachine.run (CapWidthMachine.price k xs.length) (CapWidthMachine.start k xs)).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ (CapWidthMachine.start k xs) v hd
  rw [h] at ht
  unfold CapWidthMachine.price at hn
  exact ⟨n,by omega,z,ht⟩

end Patience.Orders.Query.CapWidthTM2
