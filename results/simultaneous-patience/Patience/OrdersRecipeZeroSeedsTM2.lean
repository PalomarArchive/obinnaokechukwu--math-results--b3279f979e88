module
public import Patience.OrdersRecipeWorkspaceTM2
public import Patience.OrdersRecipeLevelSeeds

/-! # The source workspace tape emits actual zero seeds in finite control -/
@[expose] public section
namespace Patience.Orders.Query.RecipeZeroSeedsTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeZeroSeedsMachine.Config
abbrev Phase := RecipeZeroSeedsMachine.Phase
abbrev Register := RecipeWorkspaceTM2.Register

inductive Bank | raw | width | zero0 | zero1 | zero2
deriving DecidableEq, Repr, Fintype

def Alphabet : Bank → Type
  | .raw | .width => Unit
  | _ => Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .raw | .width => (inferInstance : Fintype Unit)
  | .zero0 | .zero1 | .zero2 => (inferInstance : Fintype Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .read => .pop .raw (fun _ x => x.map (fun _ => false)) (.goto (fun
      | none => .done
      | some _ => .count))
  | .count => .push .width (fun _ => ()) (jump .write0)
  | .write0 => .push .zero0 (fun _ => false) (jump .write1)
  | .write1 => .push .zero1 (fun _ => false) (jump .write2)
  | .write2 => .push .zero2 (fun _ => false) (jump .read)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .raw => c.raw
  | .width => c.width
  | .zero0 => c.zero0
  | .zero1 => c.zero1
  | .zero2 => c.zero2

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : RecipeZeroSeedsMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeZeroSeedsMachine.run,RecipeZeroSeedsMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeZeroSeedsMachine.step c) r') := by
  rcases c with ⟨p,raw,w,z0,z1,z2⟩
  cases p
  · cases raw with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeZeroSeedsMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeZeroSeedsMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (RecipeZeroSeedsMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeZeroSeedsMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_zero_seeds (w : ℕ) (r : Register) :
    let t := List.replicate w ()
    let f := List.replicate w false
    ∃ n≤5*w+2, ∃ v,
      Ticks (TM2.step machine) n (active (RecipeZeroSeedsMachine.start t) r)
        (halted ⟨.done,[],t,f,f,f⟩ v) := by
  intro t f
  have h := RecipeZeroSeedsMachine.input w
  have hp : (RecipeZeroSeedsMachine.run (5*w+1) (RecipeZeroSeedsMachine.start t)).pc=.done := by rw [h]
  obtain ⟨k,hk,v,ht⟩ := actual_execution _ (RecipeZeroSeedsMachine.start t) r hp
  rw [h] at ht
  exact ⟨k,by omega,v,ht⟩

end Patience.Orders.Query.RecipeZeroSeedsTM2
