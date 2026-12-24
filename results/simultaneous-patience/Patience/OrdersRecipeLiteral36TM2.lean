module
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersRecipeLiteral36Machine
public import Patience.OrdersStackLinker

/-! # True source literal 36 on standard finite stacks
The first physical source bit is saved, the actual low false bit is
emitted, and the existing finite literal-18 scan continues in place.
This is the exact source split, not an uncharged literal word. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLiteral36TM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := SpanWordTransformTM2.Bank
abbrev Alphabet := SpanWordTransformTM2.Alphabet
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := SpanWordTransformTM2.Register

inductive Phase
  | take | save (b : Bool) | emit | scan (q : SpanWordTransformTM2.Phase) | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def layout : Layout Alphabet Alphabet := ⟨⟨id,injective_id⟩,fun _ => Equiv.refl _⟩
def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .take => .pop .src (fun _ x => x) (.goto (fun | none => .done | some b => .save b))
  | .save b => .push .save (fun _ => b) (jump .emit)
  | .emit => .push .rev (fun _ => false) (jump (.scan (.take (.literal 18))))
  | .scan q => relocate layout Phase.scan (fun _ => .done) (SpanWordTransformTM2.machine q)
  | .done => .halt

def input (t : List Bool) (v : Register) : Cfg :=
  ⟨some .take,v,SpanWordTransformTM2.bank ⟨.done,t,[],[],[]⟩⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | take | save | emit => exact le_rfl
  | scan p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem view (s : Stacks) : project layout s = s := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem scan_after_head (b : Bool) (xs : List Bool) :
    let init : SpanWordTransformMachine.Config := ⟨.take (.literal 18),xs,[b],[false],[]⟩
    SpanWordTransformMachine.run (7*xs.length+7) init =
      ⟨.done,b::xs,[],[],bits (xs.length+1) 36⟩ := by
  intro init
  have h := RecipeLiteral36Machine.physical_nonempty b xs
  have e : RecipeLiteral36Machine.price (xs.length+1) =3+(7*xs.length+7) := by
    unfold RecipeLiteral36Machine.price
    omega
  rw [e,RecipeLiteral36Machine.run_add] at h
  change RecipeLiteral36Machine.run (7*xs.length+7) (.scan init)=_ at h
  rw [RecipeLiteral36Machine.scan_run] at h
  exact RecipeLiteral36Machine.Config.scan.inj h

theorem encoded_literal36 (t : List Bool) (v : Register) :
    ∃ k≤7*t.length+5, ∃ z, Ticks (TM2.step machine) k (input t v)
      ⟨none,z,SpanWordTransformTM2.bank ⟨.done,t,[],[],bits t.length 36⟩⟩ := by
  cases t with
  | nil =>
    let f := SpanWordTransformTM2.bank ⟨.done,[],[],[],[]⟩
    have h0 : TM2.step machine (input [] v)=some (⟨some .done,none,f⟩ : Cfg) := by
      simp only [input,TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1;funext k;cases k <;> rfl
    exact ⟨2,by decide,none,.cons h0 (ticks_one rfl)⟩
  | cons b xs =>
    let f : SpanWordTransformMachine.Config := ⟨.take (.literal 18),xs,[b],[false],[]⟩
    have hA : Ticks (TM2.step machine) 3 (input (b::xs) v)
        ⟨some (.scan (.take (.literal 18))),some b,SpanWordTransformTM2.bank f⟩ := by
      let m : Cfg := ⟨some (.save b),some b,SpanWordTransformTM2.bank ⟨.done,xs,[],[],[]⟩⟩
      let n : Cfg := ⟨some .emit,some b,SpanWordTransformTM2.bank ⟨.done,xs,[b],[],[]⟩⟩
      have h0 : TM2.step machine (input (b::xs) v)=some m := by
        simp only [input,m,TM2.step,machine,TM2.stepAux,Option.some.injEq]
        congr 1;funext k;cases k <;> rfl
      have h1 : TM2.step machine m=some n := by
        simp only [m,n,TM2.step,machine,jump,TM2.stepAux,Option.some.injEq]
        congr 1;funext k;cases k <;> rfl
      have h2 : TM2.step machine n=some ⟨some (.scan (.take (.literal 18))),some b,SpanWordTransformTM2.bank f⟩ := by
        simp only [n,TM2.step,machine,jump,TM2.stepAux,Option.some.injEq]
        congr 1;funext k;cases k <;> rfl
      exact .cons h0 (.cons h1 (ticks_one h2))
    have hR := scan_after_head b xs
    have hEnd : (SpanWordTransformMachine.run (7*xs.length+7) f).pc=.done := by
      change (SpanWordTransformMachine.run (7*xs.length+7)
        ⟨.take (.literal 18),xs,[b],[false],[]⟩).pc=.done
      rw [hR]
    obtain ⟨k,hk,z,hK⟩ := SpanWordTransformTM2.actual_execution _ f (some b) hEnd
    change Ticks (TM2.step SpanWordTransformTM2.machine) k (SpanWordTransformTM2.active f (some b))
      (SpanWordTransformTM2.halted (SpanWordTransformMachine.run (7*xs.length+7) f) z) at hK
    have e : SpanWordTransformMachine.run (7*xs.length+7) f=⟨.done,b::xs,[],[],bits (xs.length+1) 36⟩ := hR
    rw [e] at hK
    have h0 : Related layout Phase.scan (fun _ => .done) (SpanWordTransformTM2.active f (some b))
        (⟨some (.scan (.take (.literal 18))),some b,SpanWordTransformTM2.bank f⟩ : Cfg) :=
      ⟨rfl,rfl,view _⟩
    obtain ⟨s,hS,hQ,_⟩ := halt_to_next layout Phase.scan (fun _ => .done)
      SpanWordTransformTM2.machine machine (fun _ => rfl) hK h0
    rw [view] at hQ
    rw [hQ] at hS
    have hB := ticks_join hA hS
    have stop : Ticks (TM2.step machine) 1
        ⟨some .done,z,SpanWordTransformTM2.bank ⟨.done,b::xs,[],[],bits (xs.length+1) 36⟩⟩
        ⟨none,z,SpanWordTransformTM2.bank ⟨.done,b::xs,[],[],bits (xs.length+1) 36⟩⟩ := ticks_one rfl
    refine ⟨3+k+1,?_,z,ticks_join hB stop⟩
    rw [List.length_cons]
    omega

end Patience.Orders.Query.RecipeLiteral36TM2
