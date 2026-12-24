module
public import Patience.OrdersRecipeBinaryPairArithmeticTM2
public import Patience.OrdersRecipeTourColumnMachine

/-! # Exact source CapArithmetic add1 used by Tour trace addresses.
The literal-one scan writes its own word and the original packet addition
runs on separately owned inputs. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourIncrementTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Bank | source | one | out | saveL | saveR | rev | packet | trial deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | literal (p : SpanWordTransformTM2.Phase) | add (p : RecipeBinaryPairArithmeticTM2.Phase) | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .source | .out => .one | .save => .saveL | .rev => .rev
def addSlot : RecipeBinaryPairArithmeticTM2.Bank → Bank
  | .left => .source | .right => .one | .out => .out | .saveL => .saveL | .saveR => .saveR
  | .rev => .rev | .packet => .packet | .trial => .trial
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h;cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def addLayout : Layout RecipeBinaryPairArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by intro a b h;cases a <;> cases b <;> simp_all [addSlot]⟩,fun _ => Equiv.refl Bool⟩
def machine : Phase → Stmt
  | .literal p => relocate litLayout Phase.literal (fun _ => .add (.packet .plus (.left,false))) (SpanWordTransformTM2.machine p)
  | .add p => relocate addLayout Phase.add (fun _ => .done) (RecipeBinaryPairArithmeticTM2.machine p)
  | .done => .halt
def owned (x one out : List Bool) : Stacks
  | .source => x | .one => one | .out => out | _ => []
def start (x : List Bool) (v : Register) : Cfg := ⟨some (.literal (.take (.literal 1))),v,owned x [] []⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | literal p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | add p => rw [machine,relocate_calls]; exact RecipeBinaryPairArithmeticTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem framing {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) {s t : Stacks} {d : K → List Bool}
    (hp : project e s=d) (hv : ∀ k,d k=t (e.slot k))
    (hf : ∀ j,(∀ k,j≠e.slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

theorem encoded_increment {w x : ℕ} (hx : x+1<2^w) (v : Register) :
    ∃ k≤26*w+15, ∃ z, Ticks (TM2.step machine) k (start (bits w x) v)
      ⟨none,z,owned (bits w x) (bits w 1) (bits w (x+1))⟩ := by
  let X := bits w x
  let O := bits w 1
  obtain ⟨k,hk,z,t⟩ := SpanWordTransformTM2.encoded_literal 1 X v
  rw [show X.length=w from bits_length ..] at hk t
  obtain ⟨s,e,hp,hf⟩ := halt_to_next litLayout Phase.literal (fun _ => Phase.add (.packet .plus (.left,false)))
    SpanWordTransformTM2.machine machine (fun _ => rfl) t (b := start X v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned X O [] := by
    apply framing litLayout (fun _ => rfl) hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es] at e
  obtain ⟨l,hl,v',t'⟩ := RecipeBinaryPairArithmeticTM2.encoded_plus hx z
  obtain ⟨s',e',hp',hf'⟩ := halt_to_next addLayout Phase.add (fun _ => Phase.done)
    RecipeBinaryPairArithmeticTM2.machine machine (fun _ => rfl) t'
    (b := ⟨some (.add (.packet .plus (.left,false))),z,owned X O []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es' : s'=owned X O (bits w (x+1)) := by
    apply framing addLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es'] at e'
  exact ⟨k+l+1,by omega,v',ticks_join (ticks_join e e') (ticks_one rfl)⟩

end Patience.Orders.Query.RecipeTourIncrementTM2
