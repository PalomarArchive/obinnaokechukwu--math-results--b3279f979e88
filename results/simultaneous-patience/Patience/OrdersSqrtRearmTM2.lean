module
public import Patience.OrdersSqrtRearmMachine
public import Patience.OrdersRecipeLengthTM2

/-! Actual standard sqrt rearming. The unselected root and square are
physically popped to empty, and onehot shifts by actual reversals. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtRearmTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 CountedStackCompiler

abbrev Source := SqrtRearmMachine.Config
abbrev Phase := SqrtRearmMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | radicand | root | junk | square | hot | scratch | nextHot
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def pop (b : Bank) (p : Option Bool → Phase) : Stmt :=
  .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt :=
  .push b (fun _ => x) (.goto (fun _ => p))

def machine : Phase → Stmt
  | .clearRoot => pop .junk (fun | none => .clearSquare | some _ => .clearRoot)
  | .clearSquare => pop .square (fun | none => .dropLow | some _ => .clearSquare)
  | .dropLow => pop .hot (fun | none => .invalid | some _ => .scan)
  | .scan => pop .hot (fun | none => .seedHigh | some x => .save x)
  | .save x => push .scratch x .scan
  | .seedHigh => push .nextHot false .restore
  | .restore => pop .scratch (fun | none => .done | some x => .put x)
  | .put x => push .nextHot x .restore
  | .done | .invalid => .halt

def bank (c : Source) : Bank → List Bool
  | .radicand => c.radicand | .root => c.root | .junk => c.junk | .square => c.square
  | .hot => c.hot | .scratch => c.scratch | .nextHot => c.nextHot

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

def terminal : Phase → Bool
  | .done | .invalid => true
  | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p) ≤ 1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) :
    SqrtRearmMachine.run n c=c := by
  have e : SqrtRearmMachine.step c=c := by
    rcases c with ⟨pc,a,r,j,s,h,t,o⟩
    cases pc <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtRearmMachine.run,e] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨pc,a,r,j,s,h',t,o⟩
  cases pc <;> simp [terminal] at h <;> rfl

theorem step_refines (c : Source) (r : Register) (h : terminal c.pc=false) :
    ∃ z, TM2.step machine (active c r)=some (active (SqrtRearmMachine.step c) z) := by
  rcases c with ⟨pc,a,b,j,s,h',t,o⟩
  cases pc <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨j.head?,?_⟩
    cases j <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨h'.head?,?_⟩
    cases h' <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨h'.head?,?_⟩
    cases h' <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨t.head?,?_⟩
    cases t <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,push,TM2.stepAux,SqrtRearmMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (SqrtRearmMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (SqrtRearmMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : terminal c.pc=true
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · have hc' : terminal c.pc=false := Bool.eq_false_of_not_eq_true hc
      obtain ⟨r,e⟩ := step_refines c v hc'
      obtain ⟨k,hk,z,t⟩ := ih (SqrtRearmMachine.step c) r h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem physical_rearm {w a r hot candidate square : ℕ} (hw : 0<w) (hh : hot<2^w)
    (accept : Bool) (v : Register) :
    ∃ k≤6*w+3, ∃ z, Ticks (TM2.step machine) k
      (active (SqrtRearmMachine.start (bits w a) (bits w r) (bits w hot)
        (bits w candidate) (bits w square) accept) v)
      (halted ⟨.done,bits w a,bits w (if accept then candidate else r),
        [],[],[],[],bits w (hot/2)⟩ z) := by
  obtain ⟨u,hu⟩ : ∃ u, w=u+1 := ⟨w-1,by omega⟩
  have he := SqrtRearmMachine.input u a r hot candidate square (by simpa only [←hu] using hh) accept
  rw [←hu] at he
  have ht : terminal (SqrtRearmMachine.run (6*w+2)
      (SqrtRearmMachine.start (bits w a) (bits w r) (bits w hot)
        (bits w candidate) (bits w square) accept)).pc=true := by rw [he]; rfl
  obtain ⟨k,hk,z,h⟩ := actual_execution _ _ v ht
  rw [he] at h
  exact ⟨k,by omega,z,h⟩

end Patience.Orders.Query.SqrtRearmTM2
