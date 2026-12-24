module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersRecipeWorkspaceTapeMachine

/-! # Literal finite-stack work-width arithmetic
The five actual unary stacks implement the existing physical source
scan, repeat, restore and five-token padding without replacing a list.
This child can share its length bank with the preceding scan; the
fixed-A exponent tape must already exist at the interface. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeWorkspaceTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeWorkspaceTapeMachine.Config
abbrev Phase := RecipeWorkspaceTapeMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | ell | rounds | saveEll | saveRounds | width
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Unit
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def pop (b : Bank) (empty found : Phase) : Stmt :=
  .pop b (fun _ x => x.map (fun _ => false)) (.goto (fun
    | none => empty
    | some _ => found))

def push (b : Bank) (p : Phase) : Stmt := .push b (fun _ => ()) (jump p)

def machine : Phase → Stmt
  | .outer => pop .rounds (.pad 5) .saveOuter
  | .saveOuter => push .saveRounds .inner
  | .inner => pop .ell .restoreInner .saveInner
  | .saveInner => push .saveEll .emit
  | .emit => push .width .inner
  | .restoreInner => pop .saveEll .outer .putInner
  | .putInner => push .ell .restoreInner
  | .pad k => if k.val=0 then jump .restoreOuter else push .width (.pad ⟨k.val-1,by omega⟩)
  | .restoreOuter => pop .saveRounds .done .putOuter
  | .putOuter => push .rounds .restoreOuter
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .ell => c.ell
  | .rounds => c.rounds
  | .saveEll => c.saveEll
  | .saveRounds => c.saveRounds
  | .width => c.width

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | pad k => by_cases h : k.val=0 <;> simp only [machine,h,ite_true,ite_false,push,jump,stackCalls] <;> omega
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : RecipeWorkspaceTapeMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeWorkspaceTapeMachine.run,RecipeWorkspaceTapeMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeWorkspaceTapeMachine.step c) r') := by
  rcases c with ⟨p,i,a,y,z,w⟩
  cases p
  · cases a with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · cases i with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · cases y with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · rename_i k
    by_cases h0 : k.val=0
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,h0,ite_true,jump,TM2.stepAux,
        RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,h0,ite_false,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,
        Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · cases z with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipeWorkspaceTapeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeWorkspaceTapeMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (RecipeWorkspaceTapeMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeWorkspaceTapeMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_width (ell n : ℕ) (v : Register) :
    let t := List.replicate ell ()
    let e := List.replicate n ()
    ∃ k≤RecipeWorkspaceTapeMachine.price ell n+1, ∃ z,
      Ticks (TM2.step machine) k (active (RecipeWorkspaceTapeMachine.start t e) v)
        (halted ⟨.done,t,e,[],[],List.replicate (ell*n+5) ()⟩ z) := by
  intro t e
  have h := RecipeWorkspaceTapeMachine.input ell n
  have hp : (RecipeWorkspaceTapeMachine.run (RecipeWorkspaceTapeMachine.price ell n)
      (RecipeWorkspaceTapeMachine.start t e)).pc=.done := by rw [h]
  obtain ⟨k,hk,z,ht⟩ := actual_execution _ (RecipeWorkspaceTapeMachine.start t e) v hp
  rw [h] at ht
  exact ⟨k,hk,z,ht⟩

end Patience.Orders.Query.RecipeWorkspaceTM2
