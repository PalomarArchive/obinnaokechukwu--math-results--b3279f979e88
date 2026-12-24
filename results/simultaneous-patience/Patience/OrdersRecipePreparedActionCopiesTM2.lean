module
public import Patience.OrdersRecipeActionCopyTM2
public import Patience.OrdersRecipeRawGeometryFinite
public import Patience.OrdersRecipePreparedTypedGame

/-! # Direct physical handoff of numbered geometry to prepared action copies.
The source read labels keep their original owners and the score labels
are written into independent fresh banks. Missing payloads have empty
physical banks, not fictitious copies of another occupied word. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedActionCopiesTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev K := RecipeLabelTM2.Kind
abbrev Geo := RecipeRawNumberedGeometryTM2.Bank
abbrev CB := RecipeActionCopyTM2.Bank
inductive Bank | geometry (b : Geo) | copies (col : Bool) (b : CB)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeActionCopyTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | left (f : Bool) (a b : K) (p : RecipeActionCopyTM2.Phase)
  | right (f : Bool) (a b : K) (p : RecipeActionCopyTM2.Phase)
  | done (f : Bool) (a b : K)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def geoBank (f col : Bool) (b : RecipeLabelTM2.Bank) : Geo :=
  RecipeRawNumberedGeometryTM2.numberSlot f (RecipeNumberedGeometryTM2.labelSlot col b)
def slot (f col : Bool) (k : K) : CB → Bank
  | .first => match k with
    | .grid => .geometry (geoBank f col .row)
    | .pin => .geometry (geoBank f col .gridTrial)
    | .pad => .geometry (geoBank f col .pinTrial)
    | _ => .copies col .first
  | .second => match k with
    | .grid => .geometry (geoBank f col .group)
    | _ => .copies col .second
  | b => .copies col b

def layout (f c : Bool) (k : K) : Layout RecipeActionCopyTM2.Alphabet Alphabet :=
  ⟨⟨slot f c k,by intro a b h; cases f <;> cases c <;> cases k <;> cases a <;> cases b <;> simp_all [slot,geoBank,RecipeRawNumberedGeometryTM2.numberSlot,RecipeNumberedGeometryTM2.labelSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .left f a b p => relocate (layout f false a) (Phase.left f a b) (fun _ => .right f a b (.route b)) (RecipeActionCopyTM2.machine p)
  | .right f a b p => relocate (layout f true b) (Phase.right f a b) (fun _ => .done f a b) (RecipeActionCopyTM2.machine p)
  | .done .. => .halt

def owned (g : Geo → List Bool) (a b : RecipeLabelMachine.Encoded) : Stacks
  | .geometry k => g k
  | .copies false .copyFirst => RecipeActionCopyTM2.first a
  | .copies false .copySecond => RecipeActionCopyTM2.second a
  | .copies true .copyFirst => RecipeActionCopyTM2.first b
  | .copies true .copySecond => RecipeActionCopyTM2.second b
  | _ => []
def start (f : Bool) (a b : K) (g : Geo → List Bool) (v : Register) : Cfg :=
  ⟨some (.left f a b (.route a)),v,owned g .outside .outside⟩

def original (f col : Bool) (k : K) (g : Geo → List Bool) : RecipeLabelMachine.Encoded :=
  RecipeLabelTM2.action k (fun b => g (geoBank f col b))
def copied (col : Bool) (k : K) (s : Stacks) : RecipeLabelMachine.Encoded :=
  RecipeActionCopyTM2.decode k (s (.copies col .copyFirst)) (s (.copies col .copySecond))

theorem original_kind (f col : Bool) (k : K) (g : Geo → List Bool) :
    RecipeActionCopyTM2.kind (original f col k g)=k := by cases k <;> rfl

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | left f a b p => rw [machine,relocate_calls]; exact RecipeActionCopyTM2.stack_calls p
  | right f a b p => rw [machine,relocate_calls]; exact RecipeActionCopyTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem view (f col : Bool) (k : K) (s : Stacks) (j : CB) :
    project (layout f col k) s j=s (slot f col k j) := by simp [project,layout]

private theorem framing {f col : Bool} {k : K} {s target : Stacks} {d : CB → List Bool}
    (hp : project (layout f col k) s=d) (hv : ∀ j,d j=target (slot f col k j))
    (hf : ∀ j, (∀ b,j≠(layout f col k).slot b)→s j=target j) : s=target := by
  funext j
  by_cases h : ∃ b, j=slot f col k b
  · obtain ⟨b,rfl⟩ := h
    have h' := congrFun hp b
    rw [view] at h'
    exact h'.trans (hv b)
  · exact hf j (fun b e => h ⟨b,e⟩)

theorem encoded_pair (u : ℕ) (f : Bool) (a b : K) (g : Geo → List Bool)
    (x y : RawAction) (hx : original f false a g=RecipeLabelMachine.encode u x)
    (hy : original f true b g=RecipeLabelMachine.encode u y) (v : Register) :
    ∃ k≤RecipePreparedTypedGame.copyPrice u+1, ∃ z,
      Ticks (TM2.step machine) k (start f a b g v)
        ⟨none,z,owned g (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y)⟩ ∧
      copied false a (owned g (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y))=RecipeLabelMachine.encode u x ∧
      copied true b (owned g (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y))=RecipeLabelMachine.encode u y := by
  let X := RecipeLabelMachine.encode u x
  let Y := RecipeLabelMachine.encode u y
  have ha : RecipeActionCopyTM2.kind X=a := by dsimp [X]; rw [←hx]; exact original_kind f false a g
  have hb : RecipeActionCopyTM2.kind Y=b := by dsimp [Y]; rw [←hy]; exact original_kind f true b g
  obtain ⟨k,hk,z,t⟩ := RecipeActionCopyTM2.encoded_copy u x v
  obtain ⟨l,hl,z',t'⟩ := RecipeActionCopyTM2.encoded_copy u y z
  rw [ha] at t
  rw [hb] at t'
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next (layout f false a) (Phase.left f a b) (fun _ => .right f a b (.route b))
    RecipeActionCopyTM2.machine machine (fun _ => rfl) t
    (b := start f a b g v) (by
      refine ⟨rfl,rfl,?_⟩
      funext j
      rw [view]
      cases a <;> cases j <;> first | rfl | (rw [←hx]; rfl))
  have es : s=owned g X .outside := by
    apply framing hp
    · intro j; cases a <;> cases j <;> first | rfl | (rw [←hx]; rfl)
    · intro j hj
      rw [hf j hj]
      cases j with
      | geometry k => rfl
      | copies c k =>
        cases c <;> cases k <;> first | rfl | exact False.elim (hj .copyFirst rfl) | exact False.elim (hj .copySecond rfl)
  rw [es] at hs
  obtain ⟨s',hs',hp',hf'⟩ := halt_to_next (layout f true b) (Phase.right f a b) (fun _ => .done f a b)
    RecipeActionCopyTM2.machine machine (fun _ => rfl) t'
    (b := ⟨some (.right f a b (.route b)),z,owned g X .outside⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext j; rw [view]
      cases b <;> cases j <;> first | rfl | (rw [←hy]; rfl))
  have es' : s'=owned g X Y := by
    apply framing hp'
    · intro j; cases b <;> cases j <;> first | rfl | (rw [←hy]; rfl)
    · intro j hj
      rw [hf' j hj]
      cases j with
      | geometry k => rfl
      | copies c k =>
        cases c <;> cases k <;> first | rfl | exact False.elim (hj .copyFirst rfl) | exact False.elim (hj .copySecond rfl)
  rw [es'] at hs'
  refine ⟨k+l+1,by unfold RecipePreparedTypedGame.copyPrice; omega,z',ticks_join (ticks_join hs hs') (ticks_one rfl),?_,?_⟩
  · rw [copied,←ha]; exact RecipeActionCopyTM2.decode_fields X
  · rw [copied,←hb]; exact RecipeActionCopyTM2.decode_fields Y

noncomputable instance phaseFintype : Fintype Phase :=
  Fintype.ofEquiv ((Bool × K × K × RecipeActionCopyTM2.Phase) ⊕ (Bool × K × K × RecipeActionCopyTM2.Phase) ⊕ (Bool × K × K))
    { toFun := fun | .inl (f,a,b,p) => .left f a b p | .inr (.inl (f,a,b,p)) => .right f a b p | .inr (.inr (f,a,b)) => .done f a b
      invFun := fun | .left f a b p => .inl (f,a,b,p) | .right f a b p => .inr (.inl (f,a,b,p)) | .done f a b => .inr (.inr (f,a,b))
      left_inv := by rintro (⟨f,a,b,p⟩|⟨f,a,b,p⟩|⟨f,a,b⟩) <;> rfl
      right_inv := by intro p; cases p <;> rfl }

end Patience.Orders.Query.RecipePreparedActionCopiesTM2
