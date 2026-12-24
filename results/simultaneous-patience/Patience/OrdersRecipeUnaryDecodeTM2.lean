module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersRecipeUnaryDecodeMachine

/-! # Exact original unary decode by a true finite standard stack program
Each unary token is popped and two true symbols pushed. The old scratch
slot is empty before its role is exchanged with the count slot. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeUnaryDecodeTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeUnaryDecodeMachine.Config
abbrev Phase := RecipeUnaryDecodeMachine.Phase × Bool
abbrev Register := RecipeLengthTM2.Register

inductive Bank | bits | a0 | a1
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .bits => Bool
  | _ => Unit

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .bits => inferInstanceAs (Fintype Bool)
  | .a0 | .a1 => inferInstanceAs (Fintype Unit)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def current (a : Bool) : Bank := if a then .a1 else .a0

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def unitFlag (a : Bool) (x : Option (Alphabet (current a))) : Register :=
  match a with
  | false => (by simpa only [current,Bool.false_eq_true,ite_false] using x.map (fun _ => false))
  | true => (by simpa only [current,ite_true] using x.map (fun _ => false))

def unitOne (a : Bool) : Alphabet (current a) := by cases a <;> exact ()

def machine : Phase → Stmt
  | ⟨.read,a⟩ => .pop .bits (fun _ x => x) (.goto (fun
      | none => ⟨.done,a⟩
      | some x => ⟨.double x,a⟩))
  | ⟨.double b,a⟩ => .pop (current a) (fun _ x => unitFlag a x) (.goto (fun
      | none => ⟨.digit b,a⟩
      | some _ => ⟨.push1 b,a⟩))
  | ⟨.push1 b,a⟩ => .push (current (!a)) (fun _ => unitOne (!a)) (jump ⟨.push2 b,a⟩)
  | ⟨.push2 b,a⟩ => .push (current (!a)) (fun _ => unitOne (!a)) (jump ⟨.double b,a⟩)
  | ⟨.digit false,a⟩ => jump ⟨.read,!a⟩
  | ⟨.digit true,a⟩ => .push (current (!a)) (fun _ => unitOne (!a)) (jump ⟨.read,!a⟩)
  | ⟨.done,a⟩ => .load (fun _ => some a) .halt

def bank (c : Source) (a : Bool) : ∀ b : Bank, List (Alphabet b)
  | .bits => c.bits
  | .a0 => if a then c.newCount else c.count
  | .a1 => if a then c.count else c.newCount

def active (c : Source) (a : Bool) (r : Register) : Cfg := ⟨some (c.pc,a),r,bank c a⟩
def halted (c : Source) (a : Bool) : Cfg := ⟨none,some a,bank c a⟩

def nextSide (p : RecipeUnaryDecodeMachine.Phase) (a : Bool) : Bool :=
  match p with
  | .digit _ => !a
  | _ => a

def Good (c : Source) : Prop :=
  match c.pc with
  | .digit _ => c.count=[]
  | _ => True

theorem good_step (c : Source) (h : Good c) : Good (RecipeUnaryDecodeMachine.step c) := by
  rcases c with ⟨p,b,c,d⟩
  cases p
  · cases b <;> trivial
  · cases c with
    | nil => rfl
    | cons x xs => cases x;trivial
  · trivial
  · trivial
  · rename_i x
    cases x <;> trivial
  · trivial

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,a⟩
  cases p with
  | digit b => cases b <;> first | exact le_rfl | exact Nat.zero_le _
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : RecipeUnaryDecodeMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeUnaryDecodeMachine.run,RecipeUnaryDecodeMachine.step,h] using ih

theorem halting (c : Source) (a : Bool) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c a r)=some (halted c a) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (a : Bool) (r : Register) (h : c.pc≠.done) (hG : Good c) :
    ∃ r', TM2.step machine (active c a r)=
      some (active (RecipeUnaryDecodeMachine.step c) (nextSide c.pc a) r') := by
  rcases c with ⟨p,i,c,d⟩
  cases p
  · refine ⟨i.head?,?_⟩
    cases a <;> cases i <;> simp only [active,machine,TM2.step,TM2.stepAux,
      RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · cases a <;> cases c with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,machine,TM2.step,TM2.stepAux,
        RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
    | cons x xs =>
      cases x
      refine ⟨some false,?_⟩
      simp only [active,machine,TM2.step,TM2.stepAux,
        RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    cases a <;> simp only [active,machine,jump,TM2.step,TM2.stepAux,
      RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    cases a <;> simp only [active,machine,jump,TM2.step,TM2.stepAux,
      RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> rfl
  · have hc : c=[] := hG
    subst c
    rename_i b
    cases b
    · exact ⟨r,by cases a <;> rfl⟩
    · refine ⟨r,?_⟩
      cases a <;> simp only [active,machine,jump,TM2.step,TM2.stepAux,
        RecipeUnaryDecodeMachine.step,nextSide,Option.some.injEq]
      all_goals congr 1
      all_goals funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (a : Bool) (r : Register) (hg : Good c)
    (h : (RecipeUnaryDecodeMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ b, Ticks (TM2.step machine) k (active c a r)
      (halted (RecipeUnaryDecodeMachine.run n c) b) := by
  induction n generalizing c a r with
  | zero => exact ⟨1,le_rfl,a,ticks_one (halting c a r h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,a,by rw [e];exact ticks_one (halting c a r hc)⟩
    · obtain ⟨r',e⟩ := step_refines c a r hc hg
      obtain ⟨k,hk,b,ht⟩ := ih (RecipeUnaryDecodeMachine.step c) (nextSide c.pc a) r' (good_step c hg) h
      exact ⟨k+1,by omega,b,.cons e ht⟩

theorem encoded_msb {w n : ℕ} (h : n<2^w) (a : Bool) (r : Register) :
    ∃ k≤(3*n+3)*w+2, ∃ b,
      Ticks (TM2.step machine) k (active ⟨.read,(bits w n).reverse,[],[]⟩ a r)
        (halted ⟨.done,[],List.replicate n (),[]⟩ b) := by
  obtain ⟨k,hk,e⟩ := RecipeUnaryDecodeMachine.physical_msb_bits h
  have hdone : (RecipeUnaryDecodeMachine.run k ⟨.read,(bits w n).reverse,[],[]⟩).pc=.done := by rw [e]
  obtain ⟨l,hl,b,ht⟩ := actual_execution k ⟨.read,(bits w n).reverse,[],[]⟩ a r trivial hdone
  rw [e] at ht
  exact ⟨l,by omega,b,ht⟩

end Patience.Orders.Query.RecipeUnaryDecodeTM2
