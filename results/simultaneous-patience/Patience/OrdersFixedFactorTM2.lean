module
public import Patience.OrdersFixedFactorMachine
public import Patience.OrdersRecipeLengthTM2

/-! # Actual fixed order-2/36 ROM on finite control with physical address scans. -/
@[expose] public section
namespace Patience.Orders.Query.FixedFactorTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Source := FixedFactorMachine.Config
abbrev Phase := FixedFactorMachine.Control
abbrev Register := RecipeLengthTM2.Register
inductive Bank | left | right | out deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def machine : Phase → Stmt
  | ⟨t,.left a p⟩ => .pop .left (fun _ x => x) (.goto (fun
      | none => (t,.right a 0 1)
      | some b => (t,.left (a+p*(b.toNat:ℕ)) (2*p))))
  | ⟨t,.right x a p⟩ => .pop .right (fun _ x => x) (.goto (fun
      | none => (t,.emit (FixedFactorMachine.rom t x a))
      | some b => (t,.right x (a+p*(b.toNat:ℕ)) (2*p))))
  | ⟨t,.emit b⟩ => .push .out (fun _ => b) (.goto (fun _ => (t,.done)))
  | ⟨_,.done⟩ => .halt
def bank (c : Source) : Bank → List Bool | .left => c.left | .right => c.right | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (FixedFactorMachine.control c),v,bank c⟩
def halted (c : Source) (v : Register) : Cfg := ⟨none,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨t,p⟩; cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : FixedFactorMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [FixedFactorMachine.run,FixedFactorMachine.step,h] using ih

theorem halting (c : Source) (v : Register) (h : c.pc=.done) :
    TM2.step machine (active c v)=some (halted c v) := by
  simp only [active,halted,TM2.step,FixedFactorMachine.control,h]
  rfl

theorem step_refines (c : Source) (v : Register) (h : c.pc≠.done) :
    ∃ v', TM2.step machine (active c v)=some (active (FixedFactorMachine.step c) v') := by
  rcases c with ⟨t,p,x,y,o⟩
  cases p <;> try contradiction
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,FixedFactorMachine.control,FixedFactorMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨y.head?,?_⟩
    cases y <;> simp only [active,TM2.step,machine,TM2.stepAux,FixedFactorMachine.control,FixedFactorMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,FixedFactorMachine.control,FixedFactorMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (FixedFactorMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (FixedFactorMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (FixedFactorMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_fixed (t : FixedFactorMachine.Tag) (w : ℕ) (i j : Fin (size t.factor))
    (hi : i.val<2^w) (hj : j.val<2^w) (v : Register) :
    ∃ k≤2*w+4, ∃ z, Ticks (TM2.step machine) k
      (active (FixedFactorMachine.start t (bits w i.val) (bits w j.val)) v)
      (halted ⟨t,.done,[],[],[factorBit t.factor i j]⟩ z) := by
  have e := FixedFactorMachine.fixed_input t w i j hi hj
  have h : (FixedFactorMachine.run (2*w+3) (FixedFactorMachine.start t (bits w i.val) (bits w j.val))).pc=.done := by rw [e]
  obtain ⟨k,hk,z,t'⟩ := actual_execution _ _ v h
  rw [e] at t'
  exact ⟨k,hk,z,t'⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _

end Patience.Orders.Query.FixedFactorTM2
