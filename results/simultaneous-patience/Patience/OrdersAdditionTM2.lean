module
public import Patience.OrdersConditionalTM1
public import Patience.OrdersAdditionMachine

/-! # Literal finite-stack and single-tape addition
The actual source ripple circuit reads the input packet, uses a
finite register for one bit and transfers its output physically.
The ordinary-tape theorem uses the literal standard Mathlib compiler. -/
@[expose] public section
namespace Patience.Orders.Binary.AdditionTM2
open Turing
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls Bounded)

abbrev Source := AdditionMachine.Config
abbrev Phase := AdditionMachine.Control
abbrev Register := ConditionalTM2.Register
inductive Bank | input | acc | output
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .read b => .pop .input (fun _ x => x) (.goto (fun
      | none => .drain
      | some x => .readSecond b x))
  | .readSecond b x => .pop .input (fun _ y => y) (.goto (fun
      | none => .malformed
      | some y => .pushResult b x (!y)))
  | .pushResult b x ny => .push .acc (fun _ => (cell x ny b).1) (jump (.read (cell x ny b).2))
  | .drain => .pop .acc (fun _ x => x) (.goto (fun
      | none => .done
      | some x => .pushOutput x))
  | .pushOutput b => .push .output (fun _ => b) (jump .drain)
  | .done | .malformed => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .input => c.input
  | .acc => c.acc
  | .output => c.output

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

def terminal : Phase → Bool
  | .done | .malformed => true
  | _ => false

instance phaseInitial : Inhabited Phase := ⟨.read true⟩
def input (bs : List Bool) : Cfg := TM2.init Bank.input bs

theorem input_eq (bs : List Bool) : input bs=active (AdditionMachine.start bs) none := by
  change (⟨_,none,Function.update default Bank.input bs⟩ : Cfg)=_
  unfold active
  congr 1
  funext k
  cases k <;> rfl

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  rw [input_eq]
  intro k
  cases k <;> first | exact le_rfl | exact Nat.zero_le _

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) : AdditionMachine.run n c=c := by
  have hs : AdditionMachine.step c=c := by
    rcases c with ⟨p,i,a,o⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [AdditionMachine.run,hs] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨p,i,a,o⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem step_refines (c : Source) (r : Register) (h : terminal c.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (AdditionMachine.step c) r') := by
  rcases c with ⟨p,i,a,o⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,AdditionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,AdditionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,AdditionMachine.step,jump,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,TM2.stepAux,AdditionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,AdditionMachine.step,jump,Option.some.injEq]
    congr
    funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (AdditionMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (AdditionMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (AdditionMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩

theorem encoded_addition (w x y : ℕ) (h : x+y<2^w) :
    let s := ConditionalMachine.interleave (bits w x) (bits w y)
    ∃ n≤5*w+3, ∃ v, Ticks (TM2.step machine) n (input s)
      (halted ⟨.done,[],[],bits w (x+y)⟩ v) := by
  intro s
  have e := (AdditionMachine.io_correct w x y h).2
  have he : terminal (AdditionMachine.run (5*w+2) (AdditionMachine.start s)).pc=true := by
    rw [e];rfl
  obtain ⟨n,hn,v,ht⟩ := actual_execution _ (AdditionMachine.start s) none he
  rw [e,←input_eq] at ht
  exact ⟨n,hn,v,ht⟩

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.input bs)

theorem tape_input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) Bank.input bs

theorem encoded_one_tape (w x y : ℕ) (h : x+y<2^w) :
    let s := ConditionalMachine.interleave (bits w x) (bits w y)
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤(5*w+3)*(14*w+10), ∃ v,
      TrCfg (halted ⟨.done,[],[],bits w (x+y)⟩ v) z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput s) z := by
  intro s
  obtain ⟨n,hn,v,ht⟩ := encoded_addition w x y h
  have hl : s.length=2*w := (AdditionMachine.io_correct w x y h).1
  have hb : Bounded (input s).stk (2*w) := by rw [←hl]; exact input_bound s
  obtain ⟨z,t,ht',hr,hs⟩ := CountedStackCompiler.translate_run machine ht
    (tape_input_related s) (2*w) 1 hb stack_calls
  exact ⟨z,t,ht'.trans (Nat.mul_le_mul hn (by omega)),v,hr,hs⟩

end Patience.Orders.Binary.AdditionTM2
