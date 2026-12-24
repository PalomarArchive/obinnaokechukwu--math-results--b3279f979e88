module
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersRecipePhysicalResize

/-! # Direct finite-stack lowering of the source width resize
The target template is restored, excess source bits retired, and the
output obtained solely by the actual reverse/copy scan. -/

@[expose] public section
namespace Patience.Orders.Query.RecipePhysicalResizeTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipePhysicalResize.Config
abbrev Phase := RecipePhysicalResize.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | target | source | saved | rev | output
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def pop (b : Bank) (p : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)

def machine : Phase → Stmt
  | .target => pop .target (fun | none => .drain | some b => .save b)
  | .save b => push .saved b .source
  | .source => pop .source (fun | none => .emit false | some b => .emit b)
  | .emit b => push .rev b .target
  | .drain => pop .source (fun | none => .restore | some _ => .drain)
  | .restore => pop .saved (fun | none => .reverse | some b => .put b)
  | .put b => push .target b .restore
  | .reverse => pop .rev (fun | none => .done | some b => .out b)
  | .out b => push .output b .reverse
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .target => c.target
  | .source => c.source
  | .saved => c.saved
  | .rev => c.rev
  | .output => c.output

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) :
    RecipePhysicalResize.run n c=c := by
  have he : RecipePhysicalResize.step c=c := by
    rcases c with ⟨p,t,s,a,v,o⟩
    change p=.done at h
    subst p
    rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipePhysicalResize.run,he] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨p,t,s,a,v,o⟩
  change p=.done at h
  subst p
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipePhysicalResize.step c) r') := by
  rcases c with ⟨p,t,s,a,v,o⟩
  cases p <;> try contradiction
  · refine ⟨t.head?,?_⟩
    cases t <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v.head?,?_⟩
    cases v <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,jump,TM2.stepAux,RecipePhysicalResize.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipePhysicalResize.run n c).pc=.done) :
    ∃ k≤n+1, ∃ v', Ticks (TM2.step machine) k
      (active c v) (halted (RecipePhysicalResize.run n c) v') := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,v'',t⟩ := ih (RecipePhysicalResize.step c) v' h
      exact ⟨k+1,by omega,v'',.cons e t⟩

theorem encoded_resize {u w a : ℕ} (t : List Bool) (ht : t.length=w) (ha : a<2^u)
    (v : Register) :
    ∃ k≤u+8*w+5, ∃ v', Ticks (TM2.step machine) k
      (active (RecipePhysicalResize.start t (bits u a)) v)
      (halted ⟨.done,t,[],[],[],bits w a⟩ v') := by
  obtain ⟨n,hn,he⟩ := RecipePhysicalResize.physical_resize_bits t ht ha
  have ht' : (RecipePhysicalResize.run n (RecipePhysicalResize.start t (bits u a))).pc=.done := by rw [he]
  obtain ⟨k,hk,v',hK⟩ := actual_execution n _ v ht'
  rw [he] at hK
  unfold RecipePhysicalResize.price at hn
  exact ⟨k,by omega,v',hK⟩

end Patience.Orders.Query.RecipePhysicalResizeTM2
