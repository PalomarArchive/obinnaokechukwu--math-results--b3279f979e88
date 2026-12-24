module
public import Patience.OrdersRecipeTourEqualityMachine
public import Patience.OrdersRecipePairConditionalTM2
public import Patience.OrdersRecipeRawGeometryFinite

/-! # Exact source two directional conditional tests.
The reverse test reassigns the original physical owners; its trial is a
separate bank and the two flags are combined in finite control. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourEqualityTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | left | right | firstTrial | secondTrial | saveL | saveR | rev | packet | unused
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipePairConditionalTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | forward (p : RecipePairConditionalTM2.Phase)
  | reverse (b : Bool) (p : RecipePairConditionalTM2.Phase)
  | done (b : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def slot : Bool → RecipePairConditionalTM2.Bank → Bank
  | false,.left => .left | false,.right => .right | false,.trial => .firstTrial
  | true,.left => .right | true,.right => .left | true,.trial => .secondTrial
  | _,.saveL => .saveL | _,.saveR => .saveR | _,.rev => .rev | _,.packet => .packet | _,.out => .unused
def layout (b : Bool) : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨slot b,by intro a c h; cases b <;> cases a <;> cases c <;> simp_all [slot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase
  | some b => .reverse b (.packet (.left,false)) | none => .invalid
def finish (b : Bool) : Register → Phase
  | some c => .done (b && c) | none => .invalid
def machine : Phase → Stmt
  | .forward p => relocate (layout false) Phase.forward next (RecipePairConditionalTM2.machine p)
  | .reverse b p => relocate (layout true) (Phase.reverse b) (finish b) (RecipePairConditionalTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt

def owned (x y f r : List Bool) : Stacks
  | .left => x | .right => y | .firstTrial => f | .secondTrial => r | _ => []
def start (x y : List Bool) (v : Register) : Cfg :=
  ⟨some (.forward (.packet (.left,false))),v,owned x y [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | forward p => rw [machine,relocate_calls]; exact RecipePairConditionalTM2.stack_calls p
  | reverse b p => rw [machine,relocate_calls]; exact RecipePairConditionalTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem view (b : Bool) (s : Stacks) (j : RecipePairConditionalTM2.Bank) :
    project (layout b) s j=s (slot b j) := by simp [project,layout]

private theorem framing {b : Bool} {s t : Stacks} {d : RecipePairConditionalTM2.Bank → List Bool}
    (hp : project (layout b) s=d) (hv : ∀ j,d j=t (slot b j))
    (hf : ∀ j, (∀ k, j≠(layout b).slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ b', j=slot b b'
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

theorem encoded_equality {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) (v : Register) :
    ∃ k≤42*w+25, Ticks (TM2.step machine) k (start (bits w x) (bits w y) v)
      ⟨none,some (eqRun w x y).1,owned (bits w x) (bits w y)
        (bits w (conditional w x y).1.1) (bits w (conditional w y x).1.1)⟩ := by
  let a := bits w x
  let b := bits w y
  let f := bits w (if x<y then x else x-y)
  let r := bits w (if y<x then y else y-x)
  let p := decide (y≤x)
  let q := decide (x≤y)
  obtain ⟨k,hk,t⟩ := RecipePairConditionalTM2.encoded_conditional hx hy v
  obtain ⟨s,hs,hp,hfr⟩ := halt_to_next (layout false) Phase.forward next
    RecipePairConditionalTM2.machine machine (fun _ => rfl) t (b := start a b v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]; cases j <;> rfl)
  have es : s=owned a b f [] := by
    apply framing hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hfr j hj]; cases j <;> first | rfl | exact False.elim (hj .trial rfl)
  rw [es] at hs
  obtain ⟨l,hl,t'⟩ := RecipePairConditionalTM2.encoded_conditional hy hx (some p)
  obtain ⟨s',hs',hp',hf'⟩ := halt_to_next (layout true) (Phase.reverse p) (finish p)
    RecipePairConditionalTM2.machine machine (fun _ => rfl) t'
    (b := ⟨some (next (some p)),some p,owned a b f []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]; cases j <;> rfl)
  have es' : s'=owned a b f r := by
    apply framing hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj .trial rfl)
  rw [es'] at hs'
  have he : (eqRun w x y).1=(p&&q) := by
    unfold eqRun
    rw [conditional_spec hx hy,conditional_spec hy hx]
  rw [he,conditional_spec hx hy,conditional_spec hy hx]
  exact ⟨k+l+1,by omega,ticks_join (ticks_join hs hs') (ticks_one rfl)⟩

noncomputable instance phaseFintype : Fintype Phase :=
  Fintype.ofEquiv (RecipePairConditionalTM2.Phase ⊕ (Bool × RecipePairConditionalTM2.Phase) ⊕ Bool ⊕ Unit)
    { toFun := fun | .inl p => .forward p | .inr (.inl (b,p)) => .reverse b p | .inr (.inr (.inl b)) => .done b | .inr (.inr (.inr _)) => .invalid
      invFun := fun | .forward p => .inl p | .reverse b p => .inr (.inl (b,p)) | .done b => .inr (.inr (.inl b)) | .invalid => .inr (.inr (.inr ()))
      left_inv := by rintro (p|⟨b,p⟩|b|⟨⟩) <;> rfl
      right_inv := by intro p; cases p <;> rfl }

end Patience.Orders.Query.RecipeTourEqualityTM2
