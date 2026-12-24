module
public import Patience.OrdersRecipeActionCopyMachine
public import Patience.OrdersRecipeLabelTM2

/-! # Physical action copies for trace and scoring
Finite action tag selects the original one or two address banks.
Each address is copied by the actual preserving mask-true scan. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeActionCopyTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Kind := RecipeLabelTM2.Kind
inductive Bank | first | second | copyFirst | copySecond | saved | rev
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Scan | first | gridRow | gridGroup deriving DecidableEq, Repr, Fintype
inductive Phase
  | route (k : Kind)
  | scan (m : Scan) (p : SpanWordTransformTM2.Phase)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def slot : Scan → SpanWordTransformTM2.Bank → Bank
  | _,.save => .saved | _,.rev => .rev
  | .gridGroup,.src => .second | .gridGroup,.out => .copySecond
  | _,.src => .first | _,.out => .copyFirst
def layout (m : Scan) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨slot m,by intro a b h; cases m <;> cases a <;> cases b <;> simp_all [slot]⟩,fun _ => Equiv.refl Bool⟩
def scanStart (m : Scan) : Phase := .scan m (.take (.mask true))
def next : Scan → Phase | .gridRow => scanStart .gridGroup | _ => .done
def route : Kind → Phase
  | .grid => scanStart .gridRow | .pin | .pad => scanStart .first | _ => .done
def machine : Phase → Stmt
  | .route k => .goto (fun _ => route k)
  | .scan m p => relocate (layout m) (Phase.scan m) (fun _ => next m) (SpanWordTransformTM2.machine p)
  | .done => .halt

def owned (a b c d : List Bool) : Stacks
  | .first => a | .second => b | .copyFirst => c | .copySecond => d | _ => []
def start (k : Kind) (a b : List Bool) (v : Register) : Cfg := ⟨some (.route k),v,owned a b [] []⟩

def kind : RecipeLabelMachine.Encoded → Kind
  | .outside => .outside | .left => .left | .right => .right | .pin _ => .pin | .pad _ => .pad | .grid .. => .grid
def first : RecipeLabelMachine.Encoded → List Bool
  | .pin x | .pad x | .grid x _ => x | _ => []
def second : RecipeLabelMachine.Encoded → List Bool
  | .grid _ y => y | _ => []
def decode (k : Kind) (x y : List Bool) : RecipeLabelMachine.Encoded :=
  match k with
  | .outside => .outside | .left => .left | .right => .right
  | .pin => .pin x | .pad => .pad x | .grid => .grid x y

theorem decode_fields (x : RecipeLabelMachine.Encoded) : decode (kind x) (first x) (second x)=x := by cases x <;> rfl

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | scan m p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem view (m : Scan) (s : Stacks) (k : SpanWordTransformTM2.Bank) :
    project (layout m) s k=s (slot m k) := by simp [project,layout]

private theorem first_scan (m : Scan) (hm : m≠.gridGroup) (x y : List Bool) (v : Register) :
    ∃ k≤7*x.length+4, ∃ z, Ticks (TM2.step machine) k
      ⟨some (scanStart m),v,owned x y [] []⟩ ⟨some (next m),z,owned x y x []⟩ := by
  obtain ⟨k,hk,z,h⟩ := SpanWordTransformTM2.encoded_transform (.mask true) x v
  rw [SpanWordTransformMachine.word_mask_true] at h
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next (layout m) (Phase.scan m) (fun _ => next m)
    SpanWordTransformTM2.machine machine (fun _ => rfl) h
    (b := ⟨some (scanStart m),v,owned x y [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]
      cases m <;> cases j <;> first | rfl | contradiction)
  have es : s=owned x y x [] := by
    funext j
    cases m <;> try contradiction
    all_goals
      cases j
      case first => exact congrFun hp .src |> (fun e => by rwa [view] at e)
      case copyFirst => exact congrFun hp .out |> (fun e => by rwa [view] at e)
      case saved => exact congrFun hp .save |> (fun e => by rwa [view] at e)
      case rev => exact congrFun hp .rev |> (fun e => by rwa [view] at e)
      case second => exact hf .second (by intro j; cases j <;> decide)
      case copySecond => exact hf .copySecond (by intro j; cases j <;> decide)
  rw [es] at hs
  exact ⟨k,hk,z,hs⟩

private theorem second_scan (x y : List Bool) (v : Register) :
    ∃ k≤7*y.length+4, ∃ z, Ticks (TM2.step machine) k
      ⟨some (scanStart .gridGroup),v,owned x y x []⟩ ⟨some .done,z,owned x y x y⟩ := by
  obtain ⟨k,hk,z,h⟩ := SpanWordTransformTM2.encoded_transform (.mask true) y v
  rw [SpanWordTransformMachine.word_mask_true] at h
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next (layout .gridGroup) (Phase.scan .gridGroup) (fun _ => Phase.done)
    SpanWordTransformTM2.machine machine (fun _ => rfl) h
    (b := ⟨some (scanStart .gridGroup),v,owned x y x []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]; cases j <;> rfl)
  have es : s=owned x y x y := by
    funext j
    cases j
    · exact hf .first (by intro j; cases j <;> decide)
    · exact congrFun hp .src |> (fun e => by rwa [view] at e)
    · exact hf .copyFirst (by intro j; cases j <;> decide)
    · exact congrFun hp .out |> (fun e => by rwa [view] at e)
    · exact congrFun hp .save |> (fun e => by rwa [view] at e)
    · exact congrFun hp .rev |> (fun e => by rwa [view] at e)
  rw [es] at hs
  exact ⟨k,hk,z,hs⟩

theorem encoded_copy (u : ℕ) (x : RawAction) (v : Register) :
    let a := RecipeLabelMachine.encode u x
    ∃ k≤RecipeActionCopyMachine.price u+1, ∃ z,
      Ticks (TM2.step machine) k (start (kind a) (first a) (second a) v)
        ⟨none,z,owned (first a) (second a) (first a) (second a)⟩ := by
  intro a
  cases x with
  | outside | left | right =>
    exact ⟨2,by unfold RecipeActionCopyMachine.price; omega,v,.cons rfl (ticks_one rfl)⟩
  | grid x y =>
    obtain ⟨k,hk,z,t⟩ := first_scan .gridRow (by decide) (bits u x) (bits u y) v
    obtain ⟨l,hl,z',t'⟩ := second_scan (bits u x) (bits u y) z
    rw [bits_length] at hk hl
    exact ⟨1+k+l+1,by unfold RecipeActionCopyMachine.price; omega,z',
      ticks_join (ticks_join (ticks_join (ticks_one rfl) t) t') (ticks_one rfl)⟩
  | pin x | pad x =>
    obtain ⟨k,hk,z,t⟩ := first_scan .first (by decide) (bits u x) [] v
    rw [bits_length] at hk
    exact ⟨1+k+1,by unfold RecipeActionCopyMachine.price; omega,z,
      ticks_join (ticks_join (ticks_one rfl) t) (ticks_one rfl)⟩

noncomputable instance phaseFintype : Fintype Phase := by
  letI : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
  exact Fintype.ofEquiv (Kind ⊕ (Scan × SpanWordTransformTM2.Phase) ⊕ Unit)
    { toFun := fun | .inl k => .route k | .inr (.inl (m,p)) => .scan m p | .inr (.inr _) => .done
      invFun := fun | .route k => .inl k | .scan m p => .inr (.inl (m,p)) | .done => .inr (.inr ())
      left_inv := by rintro (k|⟨m,p⟩|⟨⟩) <;> rfl
      right_inv := by intro p; cases p <;> rfl }

end Patience.Orders.Query.RecipeActionCopyTM2
