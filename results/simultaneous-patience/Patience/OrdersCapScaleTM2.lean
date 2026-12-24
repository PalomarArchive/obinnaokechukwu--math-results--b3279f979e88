module
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersCapArithmeticMachine

/-! # Actual source CapArithmetic.scale4 on finite standard stacks
The literal-four, restored reverse copy, and exact schoolbook
multiplication share existing physical owners at their boundaries. -/
@[expose] public section
namespace Patience.Orders.Query.CapScaleTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | source | litSave | litRev | literal | wireSave | rev | out | mulSave | packet | inner (k : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := MultiplicationTM2.Register
abbrev Stacks := Bank → List Bool

inductive Phase
  | lit (q : SpanWordTransformTM2.Phase)
  | wire (q : SqrtSquareWireTM2.Phase)
  | mul (q : MultiplicationTM2.Phase)
  | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .source | .save => .litSave | .rev => .litRev | .out => .literal

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .literal | .saved => .wireSave | .reverse => .rev

def mulSlot : MultiplicationTM2.Bank → Bank
  | .multiplier => .rev | .factor => .source | .accumulator => .out
  | .saved => .mulSave | .packet => .packet | .inner k => .inner k

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro x y h; cases x <;> cases y <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro x y h; cases x <;> cases y <;> simp_all [wireSlot]⟩,fun _ => Equiv.refl Bool⟩

def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot,by intro x y h; cases x <;> cases y <;> simp_all [mulSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .lit q => relocate litLayout Phase.lit (fun _ => .wire .read) (SpanWordTransformTM2.machine q)
  | .wire q => relocate wireLayout Phase.wire (fun _ => .mul (.initRead,.done)) (SqrtSquareWireTM2.machine q)
  | .mul q => relocate mulLayout Phase.mul (fun _ => .done) (MultiplicationTM2.machine q)
  | .done => .halt

def owned (src l out : List Bool) : Stacks
  | .source => src | .literal => l | .out => out | _ => []

def input (x : List Bool) (v : Register) : Cfg :=
  ⟨some (.lit (.take (.literal 4))),v,owned x [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | lit q => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls q
  | wire q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | mul q => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem litView (s : Stacks) (k : SpanWordTransformTM2.Bank) :
    project litLayout s k=s (litSlot k) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem wireView (s : Stacks) (k : SqrtSquareWireTM2.Bank) :
    project wireLayout s k=s (wireSlot k) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem mulView (s : Stacks) (k : MultiplicationTM2.Bank) :
    project mulLayout s k=s (mulSlot k) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

def price (w : ℕ) := 20*w^2+29*w+12

theorem encoded_scale {w x : ℕ} (h4 : 4<2^w) (hx : x<2^w) (hf : 4*x<2^w) (r : Register) :
    ∃ n≤price w, ∃ z, Ticks (TM2.step machine) n (input (bits w x) r)
      ⟨none,z,owned (bits w x) (bits w 4) (bits w (4*x))⟩ := by
  let a := bits w 4
  let b := bits w x
  let out := bits w (4*x)
  let ini := input b r
  obtain ⟨i,hi,v,hI⟩ := SpanWordTransformTM2.encoded_literal 4 b r
  rw [bits_length] at hI
  have h0 : Related litLayout Phase.lit (fun _ => .wire .read)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 4) b) r) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [litView];cases k <;> rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next litLayout Phase.lit (fun _ => .wire .read)
    SpanWordTransformTM2.machine machine (fun _ => rfl) hI h0
  have hLit : s .literal=a := by
    have e := congrFun hP SpanWordTransformTM2.Bank.out
    rwa [litView] at e
  have hSrc : s .source=b := by
    have e := congrFun hP SpanWordTransformTM2.Bank.src
    rwa [litView] at e
  have hLS : s .litSave=[] := by have e := congrFun hP SpanWordTransformTM2.Bank.save; rwa [litView] at e
  have hLR : s .litRev=[] := by have e := congrFun hP SpanWordTransformTM2.Bank.rev; rwa [litView] at e
  obtain ⟨j,hj,u,hJ⟩ := SqrtSquareWireTM2.encoded_wire a v
  have h1 : Related wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start a) v)
      (⟨some (.wire .read),v,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [wireView]
    cases k with
    | source => exact hLit
    | saved | reverse => exact hF _ (by intro j;cases j <;> decide)
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hJ h1
  have hLeft : t .literal=a := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.source
    rwa [wireView] at e
  have hRev : t .rev=a.reverse := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.reverse
    rwa [wireView] at e
  have hSave : t .wireSave=[] := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.saved
    rwa [wireView] at e
  have hM : t .source=b := (hG _ (by intro j;cases j <;> decide)).trans hSrc
  obtain ⟨k,hk,z,hK⟩ := MultiplicationTM2.encoded_product w 4 x h4 hx hf u
  have h2 : Related mulLayout Phase.mul (fun _ => .done)
      (MultiplicationTM2.active (MultiplicationMachine.start a.reverse b) u)
      (⟨some (.mul (.initRead,.done)),u,t⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [mulView]
    cases j with
    | multiplier => exact hRev
    | factor => exact hM
    | inner j => cases j <;>
      exact (hG _ (by intro j;cases j <;> decide)).trans (hF _ (by intro j;cases j <;> decide))
    | _ => exact (hG _ (by intro j;cases j <;> decide)).trans (hF _ (by intro j;cases j <;> decide))
  obtain ⟨f,hV,hU,hH⟩ := halt_to_next mulLayout Phase.mul (fun _ => .done)
    MultiplicationTM2.machine machine (fun _ => rfl) hK h2
  have after : f=owned b a out := by
    funext j
    cases j with
    | literal => exact (hH _ (by intro k;cases k <;> decide +revert)).trans hLeft
    | litSave =>
      exact (hH _ (by intro k;cases k <;> decide +revert)).trans
        ((hG _ (by intro k;cases k <;> decide)).trans hLS)
    | litRev =>
      exact (hH _ (by intro k;cases k <;> decide +revert)).trans
        ((hG _ (by intro k;cases k <;> decide)).trans hLR)
    | wireSave => exact (hH _ (by intro k;cases k <;> decide +revert)).trans hSave
    | source => have e := congrFun hU MultiplicationTM2.Bank.factor; rwa [mulView] at e
    | out => have e := congrFun hU MultiplicationTM2.Bank.accumulator; rwa [mulView] at e
    | rev => have e := congrFun hU MultiplicationTM2.Bank.multiplier; rwa [mulView] at e
    | mulSave => have e := congrFun hU MultiplicationTM2.Bank.saved; rwa [mulView] at e
    | packet => have e := congrFun hU MultiplicationTM2.Bank.packet; rwa [mulView] at e
    | inner j =>
      have e := congrFun hU (MultiplicationTM2.Bank.inner j)
      rw [mulView] at e
      cases j <;> exact e
  rw [after] at hV
  have hA := ticks_join hS hT
  have hB := ticks_join hA hV
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,z,owned b a out⟩
      ⟨none,z,owned b a out⟩ := ticks_one rfl
  refine ⟨_,?_,z,ticks_join hB stop⟩
  simp only [a,b,bits_length] at hi hj
  unfold price
  omega

end Patience.Orders.Query.CapScaleTM2
