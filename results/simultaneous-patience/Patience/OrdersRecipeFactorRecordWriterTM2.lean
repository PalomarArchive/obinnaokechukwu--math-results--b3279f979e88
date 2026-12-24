module
public import Patience.OrdersRecipeFactorRecordWriter
public import Patience.OrdersRecipeLiteral36TM2

/-! # Standard finite-stack factor record writer
Each source size bit and unary token is popped, and each output symbol
pushed. The old payload is kept in the same physical stack. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeFactorRecordWriterTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeFactorRecordWriter.Config
abbrev Phase := RecipeFactorRecordWriter.Phase
abbrev Register := ConditionalTM2.Register

inductive Bank | size | degree | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .size => Bool
  | .degree => Unit
  | .out => TensorStreamGenerator.Symbol

noncomputable instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .size => inferInstanceAs (Fintype Bool)
  | .degree => inferInstanceAs (Fintype Unit)
  | .out => Fintype.ofFinite TensorStreamGenerator.Symbol

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .tag t => .push .out (fun _ => .tag t) (jump .degree)
  | .degree => .pop .degree (fun _ x => x.map fun _ => true)
      (.goto (fun | none => .sizeEnd | some _ => .putTick))
  | .putTick => .push .out (fun _ => .tick) (jump .degree)
  | .sizeEnd => .push .out (fun _ => .sizeEnd) (jump .size)
  | .size => .pop .size (fun _ x => x) (.goto (fun | none => .beginFactor | some b => .putSize b))
  | .putSize b => .push .out (fun _ => .sizeBit b) (jump .size)
  | .beginFactor => .push .out (fun _ => .beginFactor) (jump .done)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .size => c.size
  | .degree => c.degree
  | .out => c.out

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) :
    RecipeFactorRecordWriter.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeFactorRecordWriter.run,RecipeFactorRecordWriter.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeFactorRecordWriter.step c) r') := by
  rcases c with ⟨p,x,u,out⟩
  cases p
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨u.head?.map (fun _ => true),?_⟩
    cases u with
    | nil =>
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons a u =>
      cases a
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeFactorRecordWriter.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeFactorRecordWriter.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (RecipeFactorRecordWriter.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · rw [source_still hc (n+1)]
      exact ⟨1,by omega,v,ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeFactorRecordWriter.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_record (x : List Bool) (u : List Unit) (tag : FactorDispatchMachine.Tag)
    (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    ∃ n≤2*(x.length+u.length)+6, ∃ z, Ticks (TM2.step machine) n
      (active (RecipeFactorRecordWriter.start x u tag tail) v)
      (halted ⟨.done,[],[],.beginFactor::x.reverse.map .sizeBit++
        .sizeEnd::List.replicate u.length .tick++ .tag tag::tail⟩ z) := by
  have h := RecipeFactorRecordWriter.physical_record x u tag tail
  have hd : (RecipeFactorRecordWriter.run (RecipeFactorRecordWriter.price x.length u.length)
      (RecipeFactorRecordWriter.start x u tag tail)).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ _ v hd
  rw [h] at ht
  unfold RecipeFactorRecordWriter.price at hn
  exact ⟨n,by omega,z,ht⟩

theorem encoded_inputRecord (w : ℕ) (f : Factor) (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    ∃ n≤2*(w+1+(FactorDispatchMachine.degree f).length)+6, ∃ z,
      Ticks (TM2.step machine) n
        (active (RecipeFactorRecordWriter.start (bits (w+1) (size f))
          (FactorDispatchMachine.degree f) (FactorDispatchMachine.tag f) tail) v)
        (halted ⟨.done,[],[],TensorStreamGenerator.inputRecord w f++tail⟩ z) := by
  have h := RecipeFactorRecordWriter.physical_inputRecord w f tail
  have hd : (RecipeFactorRecordWriter.run (RecipeFactorRecordWriter.price (w+1) (FactorDispatchMachine.degree f).length)
      (RecipeFactorRecordWriter.start (bits (w+1) (size f))
        (FactorDispatchMachine.degree f) (FactorDispatchMachine.tag f) tail)).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ _ v hd
  rw [h] at ht
  unfold RecipeFactorRecordWriter.price at hn
  exact ⟨n,by omega,z,ht⟩

end Patience.Orders.Query.RecipeFactorRecordWriterTM2
