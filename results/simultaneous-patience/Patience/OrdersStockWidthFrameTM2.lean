module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersRecipeStockWidthFrameMachine

/-! # Actual source stock-cap frame on finite bit and unary stacks -/
@[expose] public section
namespace Patience.Orders.Query.StockWidthFrameTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeStockWidthFrameMachine.Config
abbrev Phase := RecipeStockWidthFrameMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | src | pad | rev | template | out
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .pad => Unit
  | _ => Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .pad => inferInstanceAs (Fintype Unit)
  | .src | .rev | .template | .out => inferInstanceAs (Fintype Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .read => .pop .src (fun _ x => x) (.goto (fun | none => .pad | some b => .writeBit b))
  | .writeBit b => .push .rev (fun _ => b) (jump .writeZero)
  | .writeZero => .push .template (fun _ => false) (jump .read)
  | .pad => .pop .pad (fun _ x => x.map (fun _ => false))
      (.goto (fun | none => .restore | some _ => .writePadBit))
  | .writePadBit => .push .rev (fun _ => false) (jump .writePadZero)
  | .writePadZero => .push .template (fun _ => false) (jump .pad)
  | .restore => .pop .rev (fun _ x => x) (.goto (fun | none => .done | some b => .output b))
  | .output b => .push .out (fun _ => b) (jump .restore)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .src => c.src
  | .pad => c.pad
  | .rev => c.rev
  | .template => c.template
  | .out => c.out

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : RecipeStockWidthFrameMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeStockWidthFrameMachine.run,RecipeStockWidthFrameMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeStockWidthFrameMachine.step c) r') := by
  rcases c with ⟨p,i,a,v,t,o⟩
  cases p
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · cases a with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      cases x
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v.head?,?_⟩
    cases v <;> simp only [active,TM2.step,machine,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeStockWidthFrameMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeStockWidthFrameMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (RecipeStockWidthFrameMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeStockWidthFrameMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_frame (x : List Bool) (n : ℕ) (r : Register) :
    ∃ k≤5*(x.length+n)+4, ∃ v,
      Ticks (TM2.step machine) k (active (RecipeStockWidthFrameMachine.start x (List.replicate n ())) r)
        (halted ⟨.done,[],[],[],List.replicate (x.length+n) false,x++List.replicate n false⟩ v) := by
  have h := RecipeStockWidthFrameMachine.physical_frame x n
  have hd : (RecipeStockWidthFrameMachine.run (RecipeStockWidthFrameMachine.price x.length n)
      (RecipeStockWidthFrameMachine.start x (List.replicate n ()))).pc=.done := by rw [h]
  obtain ⟨k,hk,v,hK⟩ := actual_execution _ _ r hd
  rw [h] at hK
  exact ⟨k,hk,v,hK⟩

end Patience.Orders.Query.StockWidthFrameTM2
