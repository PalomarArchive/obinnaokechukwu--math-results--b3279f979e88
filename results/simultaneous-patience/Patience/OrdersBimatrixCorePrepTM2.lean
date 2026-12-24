module
public import Patience.OrdersBimatrixFrontTM2

/-! # Paid binary core input owners
Copy the actual N−2 word once for the second dimension, and write the two
independent rank/quantum literal-one words from the original width template.
All scans preserve their input, and their shared temporary banks are empty
at each handoff. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixCorePrepTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Bank | template | base | baseCopy | rank | quantum | saved | rev
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | scan (k : Fin 3) (p : SpanWordTransformTM2.Phase) | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def src (k : Fin 3) : Bank := if k=0 then .base else .template
def dst (k : Fin 3) : Bank := if k=0 then .baseCopy else if k=1 then .rank else .quantum
def slot (k : Fin 3) : SpanWordTransformTM2.Bank → Bank
  | .src => src k | .out => dst k | .save => .saved | .rev => .rev
def layout (k : Fin 3) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨slot k,by intro a b h;fin_cases k <;> cases a <;> cases b <;> simp_all [slot,src,dst]⟩,fun _=>Equiv.refl Bool⟩
def next (k : Fin 3) : Phase :=
  if k=0 then .scan 1 (.take (.literal 1)) else if k=1 then .scan 2 (.take (.literal 1)) else .done
def machine : Phase → Stmt
  | .scan k p => relocate (layout k) (Phase.scan k) (fun _=>next k) (SpanWordTransformTM2.machine p)
  | .done => .halt
def owned (n b c r q : List Bool) : Stacks
  | .template => n | .base => b | .baseCopy => c | .rank => r | .quantum => q | _ => []
def start (n b : List Bool) (v : Register) : Cfg :=
  ⟨some (.scan 0 (.take (.mask true))),v,owned n b [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | scan k p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | done => exact Nat.zero_le _
private theorem view (k : Fin 3) (s : Stacks) (j : SpanWordTransformTM2.Bank) :
    project (layout k) s j=s (slot k j) := by simp [project,layout]
private theorem frame_eq (k : Fin 3) {s t : Stacks} {d : SpanWordTransformTM2.Bank→List Bool}
    (hp : project (layout k) s=d) (hv : ∀ j,d j=t (slot k j))
    (hf : ∀ j,(∀ b,j≠slot k b)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ b,j=slot k b
  · obtain ⟨b,rfl⟩ := h
    have h' := congrFun hp b
    rw [view] at h'
    exact h'.trans (hv b)
  · exact hf j (fun b e=>h ⟨b,e⟩)

theorem encoded_prep (w N B : ℕ) (v : Register) :
    ∃ k≤21*w+12, ∃ z,
      Ticks (TM2.step machine) k (start (bits w N) (bits w B) v)
        ⟨some .done,z,owned (bits w N) (bits w B) (bits w B) (bits w 1) (bits w 1)⟩ := by
  let n := bits w N
  let b := bits w B
  let one := bits w 1
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_transform (.mask true) b v
  rw [SpanWordTransformMachine.word_mask_true] at e
  have hk' : k≤7*w+4 := by simpa [b,bits_length,SpanWordTransformMachine.price] using hk
  obtain ⟨s,f,hp,hf⟩ := halt_to_next (layout 0) (Phase.scan 0) (fun _=>next 0) SpanWordTransformTM2.machine machine
    (fun _=>rfl) e (b:=start n b v) (by refine ⟨rfl,rfl,?_⟩;funext j;rw [view];cases j <;> rfl)
  have es : s=owned n b b [] [] := by
    apply frame_eq 0 hp
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es] at f
  obtain ⟨l,hl,z₁,e₁⟩ := SpanWordTransformTM2.encoded_literal 1 n z
  rw [show n.length=w from bits_length ..] at hl e₁
  obtain ⟨s₁,f₁,hp₁,hf₁⟩ := halt_to_next (layout 1) (Phase.scan 1) (fun _=>next 1) SpanWordTransformTM2.machine machine
    (fun _=>rfl) e₁ (b:=⟨some (next 0),z,owned n b b [] []⟩) (by refine ⟨rfl,rfl,?_⟩;funext j;rw [view];cases j <;> rfl)
  have es₁ : s₁=owned n b b one [] := by
    apply frame_eq 1 hp₁
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf₁ j hj];cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es₁] at f₁
  obtain ⟨m,hm,z₂,e₂⟩ := SpanWordTransformTM2.encoded_literal 1 n z₁
  rw [show n.length=w from bits_length ..] at hm e₂
  obtain ⟨s₂,f₂,hp₂,hf₂⟩ := halt_to_next (layout 2) (Phase.scan 2) (fun _=>next 2) SpanWordTransformTM2.machine machine
    (fun _=>rfl) e₂ (b:=⟨some (next 1),z₁,owned n b b one []⟩) (by refine ⟨rfl,rfl,?_⟩;funext j;rw [view];cases j <;> rfl)
  have es₂ : s₂=owned n b b one one := by
    apply frame_eq 2 hp₂
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf₂ j hj];cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es₂] at f₂
  exact ⟨k+l+m,by omega,z₂,ticks_join (ticks_join f f₁) f₂⟩

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
end Patience.Orders.Query.BimatrixCorePrepTM2
