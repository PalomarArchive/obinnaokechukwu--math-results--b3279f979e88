module
public import Patience.OrdersRecipeGeometryShapeCopies
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersStackLinker

/-! # Four actual preserving scans for numbered geometry.
The game order and both independently owned label shapes are materialized
by the very same mask-true source operation. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeometryShapeCopiesTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | game | rowOrder | colOrder | rowSquare | colSquare | rowPad | colPad | saved | rev
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool

inductive Mode | first | second | square | padding
deriving DecidableEq, Repr, Fintype

inductive Phase | work (m : Mode) (p : SpanWordTransformTM2.Phase) | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def src : Mode → Bank
  | .first => .game | .second => .rowOrder | .square => .rowSquare | .padding => .rowPad

def out : Mode → Bank
  | .first => .rowOrder | .second => .colOrder | .square => .colSquare | .padding => .colPad

def slot (m : Mode) : SpanWordTransformTM2.Bank → Bank
  | .src => src m | .out => out m | .save => .saved | .rev => .rev

def layout (m : Mode) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨slot m,by intro a b h; cases m <;> cases a <;> cases b <;> simp_all [slot,src,out]⟩,fun _ => Equiv.refl Bool⟩

def beginScan (m : Mode) : Phase := .work m (.take (.mask true))
def next : Mode → Phase
  | .first => beginScan .second | .second => beginScan .square
  | .square => beginScan .padding | .padding => .done

def machine : Phase → Stmt
  | .work m p => relocate (layout m) (Phase.work m) (fun _ => next m) (SpanWordTransformTM2.machine p)
  | .done => .halt

def owned (r rs rt s t p q : List Bool) : Stacks
  | .game => r | .rowOrder => rs | .colOrder => rt | .rowSquare => s
  | .colSquare => t | .rowPad => p | .colPad => q | _ => []

def start (r s p : List Bool) (v : Register) : Cfg :=
  ⟨some (beginScan .first),v,owned r [] [] s [] p []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | work m p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem view (m : Mode) (s : Stacks) (k : SpanWordTransformTM2.Bank) :
    project (layout m) s k=s (slot m k) := by
  simp [project,layout]

theorem scan (m : Mode) (s : Stacks) (v : Register)
    (ho : s (out m)=[]) (hs : s .saved=[]) (hr : s .rev=[]) :
    ∃ k≤7*(s (src m)).length+4, ∃ z,
      Ticks (TM2.step machine) k ⟨some (beginScan m),v,s⟩
        ⟨some (next m),z,update s (out m) (s (src m))⟩ := by
  let x := s (src m)
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_transform (.mask true) x v
  rw [SpanWordTransformMachine.word_mask_true] at e
  obtain ⟨t,ht,hp,hf⟩ := halt_to_next (layout m) (Phase.work m) (fun _ => next m)
    SpanWordTransformTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (beginScan m),v,s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext k
      cases k <;> simp [view,slot,SpanWordTransformTM2.active,SpanWordTransformTM2.bank,
        SpanWordTransformMachine.start,x,ho,hs,hr])
  have he : t=update s (out m) x := by
    funext j
    by_cases h : ∃ k, j=slot m k
    · obtain ⟨k,rfl⟩ := h
      have h' := congrFun hp k
      rw [view] at h'
      cases m <;> cases k <;> simpa [slot,src,out,SpanWordTransformTM2.bank,x,hs,hr] using h'
    · have h' := hf j (fun k eq => h ⟨k,eq⟩)
      rw [update_of_ne (show j≠out m from fun eq => h ⟨.out,eq⟩)]
      exact h'
  rw [he] at ht
  exact ⟨k,hk,z,ht⟩

theorem encoded_copies (u r rr p : ℕ) (v : Register) :
    ∃ k≤RecipeGeometryShapeCopies.price u+1, ∃ z,
      Ticks (TM2.step machine) k (start (bits u r) (bits u rr) (bits u p) v)
        ⟨none,z,owned (bits u r) (bits u r) (bits u r) (bits u rr) (bits u rr) (bits u p) (bits u p)⟩ := by
  let R := bits u r
  let S := bits u rr
  let P := bits u p
  let s0 := owned R [] [] S [] P []
  let s1 := owned R R [] S [] P []
  let s2 := owned R R R S [] P []
  let s3 := owned R R R S S P []
  let s4 := owned R R R S S P P
  have e1 : update s0 (out .first) (s0 (src .first))=s1 := by funext j; cases j <;> rfl
  have e2 : update s1 (out .second) (s1 (src .second))=s2 := by funext j; cases j <;> rfl
  have e3 : update s2 (out .square) (s2 (src .square))=s3 := by funext j; cases j <;> rfl
  have e4 : update s3 (out .padding) (s3 (src .padding))=s4 := by funext j; cases j <;> rfl
  obtain ⟨k1,h1,z1,t1⟩ := scan .first s0 v rfl rfl rfl
  obtain ⟨k2,h2,z2,t2⟩ := scan .second s1 z1 rfl rfl rfl
  obtain ⟨k3,h3,z3,t3⟩ := scan .square s2 z2 rfl rfl rfl
  obtain ⟨k4,h4,z4,t4⟩ := scan .padding s3 z3 rfl rfl rfl
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  rw [e4] at t4
  simp [s0,s1,s2,s3,src,owned,R,S,P,bits_length] at h1 h2 h3 h4
  refine ⟨k1+k2+k3+k4+1,by unfold RecipeGeometryShapeCopies.price; omega,z4,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join t1 t2) t3) t4) (ticks_one rfl)

end Patience.Orders.Query.RecipeGeometryShapeCopiesTM2
