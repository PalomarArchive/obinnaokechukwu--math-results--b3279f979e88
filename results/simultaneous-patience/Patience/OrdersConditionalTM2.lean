module
public import Patience.OrdersConditionalMachine
public import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! # Actual Mathlib TM2 compilation of the source borrow/selection machine
One source transition is executed by one finite instruction containing at
most one primitive stack access, not an opaque application of the Lean
transition function. Halt discards the metadata label only; the actual
four data stacks already carry the proved result. -/
@[expose] public section
namespace Patience.Orders.Binary.ConditionalTM2

open Turing
abbrev Cond := ConditionalMachine.Config
abbrev Phase := ConditionalMachine.Control
inductive Bank | input | original | difference | output
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type := fun _ => Bool
abbrev Register := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .left b => .pop .input (fun _ x => x) (.goto (fun
      | none => .takeOriginal b
      | some x => .right b x))
  | .right b x => .pop .input (fun _ x => x) (.goto (fun
      | none => .malformed
      | some d => .remember b x d))
  | .remember b x d => .push .original (fun _ => x) (jump (.subtract b x d))
  | .subtract b x d =>
    let u := cell x d b
    .push .difference (fun _ => u.1) (jump (.left u.2))
  | .takeOriginal b => .pop .original (fun _ x => x) (.goto (fun
      | none => .emit b
      | some x => .takeDifference b x))
  | .takeDifference b x => .pop .difference (fun _ x => x) (.goto (fun
      | none => .malformed
      | some d => .pushSelected b (if b then x else d)))
  | .pushSelected b x => .push .output (fun _ => x) (jump (.takeOriginal b))
  | .emit b => .push .output (fun _ => !b) (jump .done)
  | .done | .malformed => .halt

def bank (c : Cond) : (i : Bank) → List (Alphabet i)
  | .input => c.input
  | .original => c.original
  | .difference => c.difference
  | .output => c.output

def input (x : List Bool) : Cfg :=
  ⟨some (.left false),none,bank (ConditionalMachine.start x)⟩

def active (c : Cond) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

def halted (c : Cond) (v : Register) : Cfg := ⟨none,v,bank c⟩

def terminal : Phase → Bool
  | .done | .malformed => true
  | _ => false

/-- Actual counted transitions of any partial deterministic machine. -/
inductive Ticks {C : Type} (f : C → Option C) : ℕ → C → C → Prop where
  | nil (a : C) : Ticks f 0 a a
  | cons {n : ℕ} {a b c : C} (h : f a=some b) (t : Ticks f n b c) : Ticks f (n+1) a c

theorem ticks_join {C : Type} {f : C → Option C} {n m : ℕ} {a b c : C}
    (h : Ticks f n a b) (g : Ticks f m b c) : Ticks f (n+m) a c := by
  induction h with
  | nil x => simpa using g
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih g)

theorem ticks_one {C : Type} {f : C → Option C} {a b : C} (h : f a=some b) : Ticks f 1 a b :=
  .cons h (.nil _)

theorem step_halts (c : Cond) (v : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c v)=some (halted c v) := by
  rcases c with ⟨p,i,a,d,o⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem source_still (c : Cond) (h : terminal c.pc=true) (n : ℕ) : ConditionalMachine.run n c=c := by
  have hstep : ConditionalMachine.step c=c := by
    rcases c with ⟨p,i,a,d,o⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [ConditionalMachine.run,hstep] using ih

theorem step_refines (c : Cond) (v : Register) (h : terminal c.pc=false) :
    ∃ v', TM2.step machine (active c v)=some (active (ConditionalMachine.step c) v') := by
  rcases c with ⟨p,i,a,d,o⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,ConditionalMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,ConditionalMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,jump,ConditionalMachine.step,Option.some.injEq]
    congr
    funext k
    cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,jump,ConditionalMachine.step,Option.some.injEq]
    congr
    funext k
    cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,TM2.stepAux,ConditionalMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨d.head?,?_⟩
    cases d <;> simp only [active,TM2.step,machine,TM2.stepAux,ConditionalMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,jump,ConditionalMachine.step,Option.some.injEq]
    congr
    funext k
    cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,jump,ConditionalMachine.step,Option.some.injEq]
    congr
    funext k
    cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Cond) (v : Register)
    (h : terminal (ConditionalMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (ConditionalMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (step_halts c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (ConditionalMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩
    · have ez := source_still c hc (n+1)
      exact ⟨1,by omega,v,by rw [ez]; exact ticks_one (step_halts c v hc)⟩

theorem encoded_conditional (w x d : ℕ) (hx : x<2^w) (hd : d<2^w) :
    let inp := ConditionalMachine.interleave (bits w x) (bits w d)
    let out := decide (d≤x)::bits w (if x<d then x else x-d)
    ∃ k≤7*w+4, ∃ v, Ticks (TM2.step machine) k (input inp)
      ⟨none,v,bank ⟨.done,[],[],[],out⟩⟩ := by
  intro i o
  have h := (ConditionalMachine.io_correct w x d hx hd).2
  have ht : terminal (ConditionalMachine.run (7*w+3) (ConditionalMachine.start i)).pc=true := by
    rw [h];rfl
  obtain ⟨k,hk,z,hz⟩ := actual_execution (7*w+3) (ConditionalMachine.start i) none ht
  rw [h] at hz
  exact ⟨k,by omega,z,hz⟩

end Patience.Orders.Binary.ConditionalTM2
