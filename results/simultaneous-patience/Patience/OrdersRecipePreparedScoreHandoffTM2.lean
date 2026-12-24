module
public import Patience.OrdersRecipePreparedActionCopiesTM2
public import Patience.OrdersRecipeTourTermScoreTM2

/-! # Prepared scoring directly on the actual copied-action owners
The scorer receives only the finite answer receipt flags in control.
The width-w quantum and four possible label payloads remain in their
previous independently owned physical banks, and all other prior banks
are framed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedScoreHandoffTM2
open Turing Patience.Orders.Binary StackLinker Patience.TourOracle Patience.TourBorder
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)
abbrev Prior := RecipePreparedActionCopiesTM2.Bank
abbrev Score := RecipeTourTermScoreTM2.Bank
abbrev CPhase := RecipeTourTermScoreTM2.Phase
abbrev Register := RecipeTourTermScoreTM2.Register
abbrev Spent := RecipePreparedReadController.Spent
inductive Bank | prior (b : Prior) | score (b : Score)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | score (p : CPhase) | done (flip : Bool) | invalid
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def slot : Score → Bank
  | .quantum => .prior (.geometry (.raw .q))
  | .body .leftFirst => .prior (.copies false .copyFirst)
  | .body .leftSecond => .prior (.copies false .copySecond)
  | .body .rightFirst => .prior (.copies true .copyFirst)
  | .body .rightSecond => .prior (.copies true .copySecond)
  | b => .score b
def back : Bank → Score
  | .prior (.geometry (.raw .q)) => .quantum
  | .prior (.copies false .copyFirst) => .body .leftFirst
  | .prior (.copies false .copySecond) => .body .leftSecond
  | .prior (.copies true .copyFirst) => .body .rightFirst
  | .prior (.copies true .copySecond) => .body .rightSecond
  | .score b => b
  | _ => .quantum
theorem slot_inverse : Function.LeftInverse back slot := by
  intro b
  cases b with
  | body b => cases b <;> rfl
  | _ => rfl
def layout : Layout RecipeTourTermScoreTM2.Alphabet Alphabet :=
  ⟨⟨slot,slot_inverse.injective⟩,fun _ => Equiv.refl Bool⟩
def finish : Register → Phase
  | some b => .done b | none => .invalid
def machine : Phase → Stmt
  | .score p => relocate layout Phase.score finish (RecipeTourTermScoreTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt

def owned (s : Prior → List Bool) : Stacks
  | .prior b => s b | .score _ => []
def start (s : Prior → List Bool) (a b : RecipeLabelTM2.Kind) (r : RecipeTourTermScoreTM2.Response) (v : Register) : Cfg :=
  ⟨some (.score (.route a b r.head r.pair)),v,owned s⟩

def outputBank (f : Bool) : Bank := slot (RecipeTourTermScoreTM2.outputBank f)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | score p => rw [machine,relocate_calls]; exact RecipeTourTermScoreTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem view (s : Stacks) (k : Score) : project layout s k=s (slot k) := by
  simp [project,layout]

theorem encoded_score {u q : ℕ} (hQ : q<2^u) (h1 : 1<2^u)
    (x y : RawAction) (hx : RecipeTourBodyScoreMachine.fits u x) (hy : RecipeTourBodyScoreMachine.fits u y)
    (s : Prior → List Bool)
    (hq : s (.geometry (.raw .q))=bits u q)
    (hx1 : s (.copies false .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode u x))
    (hx2 : s (.copies false .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode u x))
    (hy1 : s (.copies true .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode u y))
    (hy2 : s (.copies true .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode u y))
    (r : Spent) (v : Register) :
    ∃ k≤RecipeTourTermScoreMachine.price u+6, ∃ f banks,
      Ticks (TM2.step machine) k
        (start s (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode u x))
          (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode u y))
          (RecipeTourTermScoreMachine.response (RecipeLabelMachine.encode u x) r) v)
        ⟨some (.done f),some f,banks⟩ ∧
      banks (outputBank f)=bits u (termRun u q x y r.bits).1 ∧
      ∀ j : Bank, (∀ b,j≠slot b) → banks j=owned s j := by
  let X := RecipeLabelMachine.encode u x
  let Y := RecipeLabelMachine.encode u y
  let a := RecipeTourTermScoreMachine.response X r
  obtain ⟨k,hk,f,banks,t,hout⟩ := RecipeTourTermScoreTM2.encoded_termRun x y r hQ h1 hx hy v
  obtain ⟨s',hs,hp,hf⟩ := halt_to_next layout Phase.score finish
    RecipeTourTermScoreTM2.machine machine (fun _ => rfl) t
    (b := start s (RecipeActionCopyTM2.kind X) (RecipeActionCopyTM2.kind Y) a v) (by
      refine ⟨rfl,rfl,?_⟩
      funext j
      rw [view]
      cases j with
      | quantum => exact hq
      | body b =>
        cases b
        case leftFirst => exact hx1
        case leftSecond => exact hx2
        case rightFirst => exact hy1
        case rightSecond => exact hy2
        all_goals rfl
      | _ => rfl)
  refine ⟨k,hk,f,s',hs,?_,?_⟩
  · have e := congrFun hp (RecipeTourTermScoreTM2.outputBank f)
    rw [view] at e
    exact e.trans hout
  · exact hf

theorem encoded_score_from_answers {u k p q : ℕ} (hQ : q<2^u) (h1 : 1<2^u)
    (hr : k+1<2^u) (hp : p≤2^u) (B : Oracle) (x y : TourAction k p)
    (s : Prior → List Bool) (hq : s (.geometry (.raw .q))=bits u q)
    (hx1 : s (.copies false .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode u (rawAction x)))
    (hx2 : s (.copies false .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode u (rawAction x)))
    (hy1 : s (.copies true .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode u (rawAction y)))
    (hy2 : s (.copies true .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode u (rawAction y)))
    (r : Spent) (hrc : r.bits=(trace x y).map (answerAt B)) (v : Register) :
    ∃ n≤RecipeTourTermScoreMachine.price u+6, ∃ f banks,
      Ticks (TM2.step machine) n
        (start s (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode u (rawAction x)))
          (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode u (rawAction y)))
          (RecipeTourTermScoreMachine.response (RecipeLabelMachine.encode u (rawAction x)) r) v)
        ⟨some (.done f),some f,banks⟩ ∧
      banks (outputBank f)=bits u (entry B q x y) ∧
      ∀ j : Bank, (∀ b,j≠slot b) → banks j=owned s j := by
  obtain ⟨n,hn,f,banks,t,he,hf⟩ := encoded_score hQ h1 (rawAction x) (rawAction y)
    (RecipePreparedTypedGame.actionFits hr hp x) (RecipePreparedTypedGame.actionFits hr hp y)
    s hq hx1 hx2 hy1 hy2 r v
  rw [hrc,(termRun_spec B q h1 hQ hr hp x y).1] at he
  exact ⟨n,hn,f,banks,t,he,hf⟩

noncomputable instance phaseFintype : Fintype Phase :=
  Fintype.ofEquiv (CPhase ⊕ Bool ⊕ Unit)
    { toFun := fun | .inl p => .score p | .inr (.inl b) => .done b | .inr (.inr _) => .invalid
      invFun := fun | .score p => .inl p | .done b => .inr (.inl b) | .invalid => .inr (.inr ())
      left_inv := by rintro (p|b|⟨⟩) <;> rfl
      right_inv := by intro p; cases p <;> rfl }

end Patience.Orders.Query.RecipePreparedScoreHandoffTM2
