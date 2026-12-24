module
public import Patience.OrdersTensorStreamRefinement
public import Patience.OrdersPreparedTapeCopiesTM2

/-! # Actual parser for one prepared tensor factor
Each stream symbol is read and consumed only in the matching source phase.
Malformed symbols are not consumed; an actual peek guards the pop. Unary
degree tokens and actual divisor bits enter their respective physical banks. -/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Source := TensorStreamMachine.Config
abbrev Phase := TensorStreamMachine.Phase
abbrev Symbol := TensorStreamMachine.Symbol
abbrev Register := Option Symbol
inductive Bank | source | degree | divisor deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type | .source => Symbol | .degree => Unit | .divisor => Bool
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _ => p)

def tagValid : Register → Bool | some (.tag _) => true | _ => false
def degreeValid : Register → Bool | some .tick | some .degreeEnd => true | _ => false
def wordValid : Register → Bool | some (.digit _) | some .wordEnd => true | _ => false

def machine : Phase → Stmt
  | .readTag => .peek .source (fun _ x => x)
      (.branch tagValid (.pop .source (fun _ x => x) (.goto (fun | some (.tag t) => .readDegree t | _ => .invalid)))
        (.goto (fun | none => .exhausted | _ => .invalid)))
  | .readDegree t => .peek .source (fun _ x => x)
      (.branch degreeValid (.pop .source (fun _ x => x) (.goto (fun
        | some .tick => .putDegree t | some .degreeEnd => .readWord t | _ => .invalid))) (jump .invalid))
  | .putDegree t => .push .degree (fun _ => ()) (jump (.readDegree t))
  | .readWord t => .peek .source (fun _ x => x)
      (.branch wordValid (.pop .source (fun _ x => x) (.goto (fun
        | some (.digit b) => .putWord t b | some .wordEnd => .ready t | _ => .invalid))) (jump .invalid))
  | .putWord t b => .push .divisor (fun _ => b) (jump (.readWord t))
  | .ready t => .load (fun _ => some (.tag t)) .halt
  | .exhausted => .load (fun _ => none) .halt
  | .invalid => .load (fun _ => some .wordEnd) .halt

def bank (c : Source) : (k : Bank) → List (Alphabet k)
  | .source => c.source | .degree => c.degree | .divisor => c.divisor
def active (c : Source) (v : Register) : Cfg := ⟨some c.phase,v,bank c⟩
def terminal : Phase → Bool | .ready _ | .exhausted | .invalid => true | _ => false
def result : Phase → Register | .ready t => some (.tag t) | .exhausted => none | _ => some .wordEnd
def halted (c : Source) : Cfg := ⟨none,result c.phase,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> first | exact le_rfl | exact Nat.le_succ _ | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.phase=true) (n : ℕ) : TensorStreamMachine.run n c=c := by
  have e : TensorStreamMachine.step c=c := by
    rcases c with ⟨p,s,d,b⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [TensorStreamMachine.run,e] using ih

theorem halting (c : Source) (v : Register) (h : terminal c.phase=true) :
    TM2.step machine (active c v)=some (halted c) := by
  rcases c with ⟨p,s,d,b⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem step_refines (c : Source) (v : Register) (h : terminal c.phase=false) :
    ∃ v', TM2.step machine (active c v)=some (active (TensorStreamMachine.step c) v') := by
  rcases c with ⟨p,s,d,b⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨s.head?,?_⟩
    cases s
    · rfl
    · rename_i x xs
      cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,tagValid,bank,TensorStreamMachine.step,Option.some.injEq,cond,List.head?_cons]
      all_goals dsimp only [List.head?,List.tail]
      all_goals try rfl
      congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s
    · rfl
    · rename_i x xs
      cases x <;> simp only [active,TM2.step,machine,jump,TM2.stepAux,degreeValid,bank,TensorStreamMachine.step,Option.some.injEq,cond,List.head?_cons]
      all_goals dsimp only [List.head?,List.tail]
      all_goals try rfl
      all_goals congr
      all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TensorStreamMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s
    · rfl
    · rename_i x xs
      cases x <;> simp only [active,TM2.step,machine,jump,TM2.stepAux,wordValid,bank,TensorStreamMachine.step,Option.some.injEq,cond,List.head?_cons]
      all_goals dsimp only [List.head?,List.tail]
      all_goals try rfl
      all_goals congr
      all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TensorStreamMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (TensorStreamMachine.run n c).phase=true) :
    ∃ k≤n+1, Ticks (TM2.step machine) k (active c v) (halted (TensorStreamMachine.run n c)) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.phase with
    | false =>
      obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,t⟩ := ih (TensorStreamMachine.step c) v' h
      exact ⟨k+1,by omega,.cons e t⟩
    | true =>
      have e := source_still hc (n+1)
      exact ⟨1,by omega,by rw [e]; exact ticks_one (halting c v hc)⟩

theorem encoded_record (w : ℕ) (f : Factor) (fs : List Factor) (v : Register) :
    ∃ k≤TensorStreamMachine.transferPrice w f+1,
      Ticks (TM2.step machine) k (active (TensorStreamMachine.start (TensorStreamMachine.prepared w (f::fs))) v)
      (halted ⟨.ready (FactorDispatchMachine.tag f),TensorStreamMachine.prepared w fs,
        FactorDispatchMachine.degree f,bits (w+1) (width fs)⟩) := by
  have e := TensorStreamMachine.prepared_record w f fs
  have h : terminal (TensorStreamMachine.run (TensorStreamMachine.transferPrice w f)
      (TensorStreamMachine.start (TensorStreamMachine.prepared w (f::fs)))).phase=true := by rw [e]; rfl
  obtain ⟨k,hk,t⟩ := actual_execution _ _ v h
  rw [e] at t
  exact ⟨k,hk,t⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _

end Patience.Orders.Query.TensorStreamTM2
