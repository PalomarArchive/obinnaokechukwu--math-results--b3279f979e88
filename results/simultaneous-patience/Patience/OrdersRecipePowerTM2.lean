module
public import Patience.OrdersRecipePowerLoopTM2
public import Patience.OrdersSpanWordTransformTM2

/-! # Original complete source power stage from stored exponent and base
The finite literal-one initializer starts the verified schoolbook
power loop in place. The original base is restored once and then
physically preserved. No prepared accumulator is required. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePowerTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Scratch | save | rev
deriving DecidableEq, Repr, Fintype

abbrev Bank := RecipePowerLoopTM2.Bank ⊕ Scratch
abbrev Alphabet : Bank → Type
  | .inl k => RecipePowerLoopTM2.Alphabet k
  | .inr _ => Bool

instance bankSymbols : ∀ k : Bank, Fintype (Alphabet k)
  | .inl k => RecipePowerLoopTM2.bankSymbols k
  | .inr _ => inferInstanceAs (Fintype Bool)

abbrev Register := RecipePowerLoopTM2.Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

inductive Phase
  | lit (p : SpanWordTransformTM2.Phase)
  | pow (p : RecipePowerLoopTM2.Phase)
  | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .inl .base
  | .save => .inr .save
  | .rev => .inr .rev
  | .out => .inl .a0

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro k l h; cases k <;> cases l <;> simp_all [litSlot]⟩,
    fun k => match k with
      | .src | .save | .rev | .out => Equiv.refl Bool⟩

def powLayout : Layout RecipePowerLoopTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def machine : Phase → Stmt
  | .lit p => relocate litLayout Phase.lit (fun _ => .pow (.ready false)) (SpanWordTransformTM2.machine p)
  | .pow p => relocate powLayout Phase.pow (fun _ => .done) (RecipePowerLoopTM2.machine p)
  | .done => .halt

def stackWords (a : Bool) (u : List Unit) (base acc : List Bool) : Stacks
  | .inl k => RecipePowerLoopTM2.owned a u base acc [] [] k
  | .inr _ => []

def initial (u : List Unit) (base : List Bool) (r : Register) : Cfg :=
  ⟨some (.lit (.take (.literal 1))),r,stackWords false u base []⟩

theorem powView (s : Stacks) (k : RecipePowerLoopTM2.Bank) :
    project powLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | lit p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | pow p => rw [machine,relocate_calls]; exact RecipePowerLoopTM2.stack_calls p
  | done => exact Nat.zero_le _

theorem encoded_source_power {w b n : ℕ} (hb : b<2^w) (hp : 0<b) (hf : b^n<2^w) (r : Register) :
    let u := List.replicate n ()
    let base := bits w b
    let a := RecipePowerLoopTM2.outputSide n false
    ∃ k≤RecipePowerMachine.price w n+2,
      Ticks (TM2.step machine) k (initial u base r)
        ⟨none,some a,stackWords a [] base (bits w (b^n))⟩ := by
  intro u base a
  obtain ⟨k,hk,v,hK⟩ := SpanWordTransformTM2.encoded_literal 1 base r
  have h0 : Related litLayout Phase.lit (fun _ => .pow (.ready false))
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 1) base) r) (initial u base r) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j <;> (change (List.map id _) = _; rw [List.map_id_fun]; rfl)
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next litLayout Phase.lit (fun _ => .pow (.ready false))
    SpanWordTransformTM2.machine machine (fun _ => rfl) hK h0
  have hs : s=stackWords false u base (bits w 1) := by
    funext j
    cases j with
    | inl j =>
      cases j with
      | base =>
        have e := congrFun hP SpanWordTransformTM2.Bank.src
        change List.map id (s (.inl .base))=base at e
        rw [List.map_id_fun] at e
        exact e
      | a0 =>
        have e := congrFun hP SpanWordTransformTM2.Bank.out
        change List.map id (s (.inl .a0))=bits base.length 1 at e
        rw [List.map_id_fun,show base.length=w from bits_length _ _] at e
        exact e
      | _ =>
        apply hF
        intro j
        cases j <;> decide +revert
    | inr j =>
      cases j with
      | save =>
        have e := congrFun hP SpanWordTransformTM2.Bank.save
        change List.map id (s (.inr .save))=[] at e
        rw [List.map_id_fun] at e
        exact e
      | rev =>
        have e := congrFun hP SpanWordTransformTM2.Bank.rev
        change List.map id (s (.inr .rev))=[] at e
        rw [List.map_id_fun] at e
        exact e
  let d : Cfg := ⟨some (.pow (.ready false)),v,s⟩
  have h1 : Related powLayout Phase.pow (fun _ => .done)
      (RecipePowerLoopTM2.cfg (.ready false) v
        (RecipePowerLoopTM2.owned false u base (bits w 1) [] [])) d := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [powView]
    change s (.inl j)=_
    rw [hs]
    rfl
  have hfit : 1*b^n<2^w := by simpa only [Nat.one_mul] using hf
  obtain ⟨l,hl,hL⟩ := RecipePowerLoopTM2.encoded_power hb hp hfit false v
  simp only [Nat.one_mul] at hL
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next powLayout Phase.pow (fun _ => .done)
    RecipePowerLoopTM2.machine machine (fun _ => rfl) hL h1
  have ht : t=stackWords a [] base (bits w (b^n)) := by
    funext j
    cases j with
    | inl j =>
      have e := congrFun hQ j
      rw [powView] at e
      exact e
    | inr j =>
      have e := hG (.inr j) (by intro k h; cases h)
      change t (.inr j)=s (.inr j) at e
      rw [hs] at e
      exact e
  rw [ht] at hT
  have stop : Ticks (TM2.step machine) 1
      ⟨some .done,some a,stackWords a [] base (bits w (b^n))⟩
      ⟨none,some a,stackWords a [] base (bits w (b^n))⟩ := ticks_one rfl
  refine ⟨k+l+1,?_,ticks_join (ticks_join hS hT) stop⟩
  have hh : k≤7*w+4 := by simpa only [base,bits_length] using hk
  unfold RecipePowerMachine.price
  omega

theorem source_endpoint {w b n : ℕ} (hb : b<2^w) (hp : 0<b) (hf : b^n<2^w) (r : Register) :
    let u := List.replicate n ()
    let base := bits w b
    let a := RecipePowerLoopTM2.outputSide n false
    RecipePowerMachine.Within (RecipePowerMachine.price w n) (RecipePowerMachine.start u base)
      (.done base (bits w (b^n))) ∧
    ∃ k≤RecipePowerMachine.price w n+2,
      Ticks (TM2.step machine) k (initial u base r)
        ⟨none,some a,stackWords a [] base (bits w (b^n))⟩ := by
  have h := RecipePowerMachine.physical_powW hb hp hf
  rw [powW_spec w b n hp hb hf] at h
  exact ⟨h,encoded_source_power hb hp hf r⟩

end Patience.Orders.Query.RecipePowerTM2
