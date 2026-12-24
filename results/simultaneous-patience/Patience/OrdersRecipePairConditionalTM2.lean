module
public import Patience.OrdersRecipePairConditional
public import Patience.OrdersRecipeBinaryPairArithmeticTM2
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersAdditionTM2
public import Patience.OrdersStackLinker

/-! # Conditional pair with physical finite comparison flag.
The actual source packet and conditional subtract return both operands,
the trial payload and a one-bit flag, with no mask scan. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePairConditionalTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | left | right | saveL | saveR | rev | packet | trial | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | packet (p : SpanPacketTM2.Phase)
  | sub (p : ConditionalTM2.Phase)
  | flag | done | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def packetSlot : SpanPacketTM2.Bank → Bank
  | .left => .left | .right => .right | .saveL => .saveL | .saveR => .saveR | .reversed => .rev | .packet => .packet
def subSlot : ConditionalTM2.Bank → Bank
  | .input => .packet | .original => .saveL | .difference => .saveR | .output => .trial
def packetLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro a b h;cases a <;> cases b <;> simp_all [packetSlot]⟩,fun _ => Equiv.refl Bool⟩
def subLayout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h;cases a <;> cases b <;> simp_all [subSlot]⟩,fun _ => Equiv.refl Bool⟩
def machine : Phase → Stmt
  | .packet p => relocate packetLayout Phase.packet (fun _ => .sub (.left false)) (SpanPacketTM2.machine p)
  | .sub p => relocate subLayout Phase.sub (fun _ => .flag) (ConditionalTM2.machine p)
  | .flag => .pop .trial (fun _ x => x) (.goto (fun | none => .invalid | some _ => .done))
  | .done | .invalid => .halt

def owned (x y p t o : List Bool) : Stacks
  | .left => x | .right => y | .packet => p | .trial => t | .out => o | _ => []

def start (x y : List Bool) (v : Register) : Cfg :=
  ⟨some (.packet (.left,false)),v,owned x y [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | packet p => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | sub p => rw [machine,relocate_calls]; cases p <;> first | exact le_rfl | exact Nat.zero_le _
  | flag => exact le_rfl
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem framed {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) {s target : Stacks} {a : K → List Bool}
    (hp : project e s=a) (hv : ∀ k, a k=target (e.slot k))
    (hf : ∀ j, (∀ k, j≠e.slot k)→ s j=target j) : s=target := by
  funext j
  by_cases h : ∃ k, j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k eq => h ⟨k,eq⟩)

theorem packet_execution (x y : List Bool) (he : x.length=y.length) (v : Register) :
    ∃ k≤14*x.length+6, ∃ z,
    Ticks (TM2.step machine) k (start x y v)
      ⟨some (.sub (.left false)),z,owned x y (ConditionalMachine.interleave x y) [] []⟩ := by
  obtain ⟨k,hk,z,h⟩ := SpanPacketTM2.encoded_packet false x y he v
  simp only [Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil,SpanPacketMachine.price] at hk h
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next packetLayout Phase.packet (fun _ => Phase.sub (.left false))
    SpanPacketTM2.machine machine (fun _ => rfl) h (b := start x y v) (by
      refine ⟨rfl,rfl,?_⟩
      funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have e : s=owned x y (ConditionalMachine.interleave x y) [] [] := by
    apply framed packetLayout (fun _ => rfl) hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .packet rfl)
  rw [e] at hs
  exact ⟨k,hk,z,hs⟩

theorem encoded_conditional {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) (v : Register) :
    ∃ k≤21*w+12, Ticks (TM2.step machine) k (start (bits w x) (bits w y) v)
      ⟨none,some (decide (y≤x)),owned (bits w x) (bits w y) [] (bits w (if x<y then x else x-y)) []⟩ := by
  let a := bits w x
  let b := bits w y
  let p := ConditionalMachine.interleave a b
  let trial := bits w (if x<y then x else x-y)
  let ok := decide (y≤x)
  obtain ⟨k,hk,z,ht⟩ := packet_execution a b (by simp [a,b,bits_length]) v
  have e := (ConditionalMachine.io_correct w x y hx hy).2
  have hp : ConditionalTM2.terminal (ConditionalMachine.run (7*w+3) (ConditionalMachine.start p)).pc=true := by rw [e]; rfl
  obtain ⟨l,hl,z',h'⟩ := ConditionalTM2.actual_execution _ (ConditionalMachine.start p) z hp
  rw [e] at h'
  obtain ⟨s,hs,hp',hf⟩ := halt_to_next subLayout Phase.sub (fun _ => Phase.flag)
    ConditionalTM2.machine machine (fun _ => rfl) h'
    (b := ⟨some (.sub (.left false)),z,owned a b p [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned a b [] (ok::trial) [] := by
    apply framed subLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .input rfl) | exact False.elim (hj .output rfl)
  rw [es] at hs
  have ef : TM2.step machine ⟨some .flag,z',owned a b [] (ok::trial) []⟩=
      some ⟨some .done,some ok,owned a b [] trial []⟩ := by
    simp only [machine,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext j; cases j <;> rfl
  simp [a,bits_length] at hk
  exact ⟨k+l+1+1,by omega,ticks_join (ticks_join (ticks_join ht hs) (ticks_one ef)) (ticks_one rfl)⟩

end Patience.Orders.Query.RecipePairConditionalTM2
