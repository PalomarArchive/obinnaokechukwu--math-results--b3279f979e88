module
public import Patience.OrdersRectangleGeometryTraceTM2
public import Patience.OrdersRecipeReceiptFlags

/-! # Actual source score from finite receipt flags and five physical owners

The scorer's quantum and four pre-copied label words are static aliases
of the existing trace head banks. Every other bank is fresh. Only the
shape and at most three answer bits appear in finite control. The proof
reifies those flags to the source receipt type, but no address word is
reconstructed, stored in program control, or inspected by the machine. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleReceiptScoreTM2
open Turing Patience.TourBorder Patience.TourOracle Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)

abbrev Prior := RectangleGeometryTraceTM2.Bank
abbrev Score := RecipePreparedScoreHandoffTM2.Bank
abbrev Bank := Prior ⊕ Score
abbrev Register := RecipePreparedScoreHandoffTM2.Register
abbrev K := RecipeLabelTM2.Kind
abbrev Alphabet : Bank → Type
 | .inl k => RectangleGeometryTraceTM2.Alphabet k
 | .inr _ => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Action := RecipeLabelMachine.Encoded

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Prior ⊕ Score))

abbrev Receipt := RecipeReceiptFlags.Receipt
def receiptBits (o : Receipt) : List Bool := o.bits
def receiptModel (o : Receipt) : RecipePreparedReadController.Spent :=
  o.toSpent (fun _ => ([],[]))

theorem model_bits (o : Receipt) : (receiptModel o).bits=receiptBits o :=
  RecipeReceiptFlags.Receipt.toSpent_bits _ _

def response (a : K) (o : Receipt) : RecipeTourTermScoreTM2.Response :=
  match a,o with
  | _,.nil => ⟨false,none⟩
  | _,.once x => ⟨x,none⟩
  | .grid,.twice x _ => ⟨x,none⟩
  | .grid,.thrice x y z => ⟨x,some (y,z)⟩
  | _,.twice x y | _,.thrice x y _ => ⟨x,some (x,y)⟩

theorem response_eq (x : Action) (o : Receipt) :
    response (RecipeActionCopyTM2.kind x) o=RecipeTourTermScoreMachine.response x (receiptModel o) := by
  cases x <;> cases o <;> rfl

def owner : Score → Option Prior
  | .prior (.geometry (.raw .q)) => some RectangleGeometryTraceTM2.quantum
  | .prior (.copies c .copyFirst) => some (RectangleGeometryTraceTM2.scoreKey c .copyFirst)
  | .prior (.copies c .copySecond) => some (RectangleGeometryTraceTM2.scoreKey c .copySecond)
  | _ => none

def slot (b : Score) : Bank :=
  match owner b with
  | some k => .inl k
  | none => .inr b

def back : Prior → Score
  | .inr (.inl (.copies c .copyFirst)) => .prior (.copies c .copyFirst)
  | .inr (.inl (.copies c .copySecond)) => .prior (.copies c .copySecond)
  | _ => .prior (.geometry (.raw .q))
private theorem owner_inv (b : Score) (k : Prior) (h : owner b=some k) : back k=b := by
  cases b with
  | score => cases h
  | prior b =>
    cases b with
    | copies c b => cases b <;> (first | cases h;rfl | cases h)
    | geometry b =>
      cases b with
      | raw b => cases b <;> (first | cases h;rfl | cases h)
      | numbered => cases h

theorem owner_bool (b : Score) (k : Prior) (h : owner b=some k) :
    RectangleGeometryTraceTM2.Alphabet k=Bool := by
  cases b with
  | score => cases h
  | prior b =>
    cases b with
    | copies c b => cases b <;> (first | cases h;rfl | cases h)
    | geometry b =>
      cases b with
      | raw b => cases b <;> (first | cases h;rfl | cases h)
      | numbered => cases h

def layout : Layout RecipePreparedScoreHandoffTM2.Alphabet Alphabet :=
  ⟨⟨slot,by
      intro a b h
      unfold slot at h
      cases A : owner a <;> cases B : owner b <;> rw [A,B] at h
      · exact Sum.inr_injective h
      · cases h
      · cases h
      · have hb := Sum.inl_injective h
        cases hb
        exact (owner_inv a _ A).symm.trans (owner_inv b _ B)⟩,
    fun k => by
      change Bool ≃ Alphabet (slot k)
      unfold slot
      split
      next j h =>
        change Bool ≃ RectangleGeometryTraceTM2.Alphabet j
        rw [owner_bool k j h]
      next => exact Equiv.refl Bool⟩

inductive Phase | score (p : RecipePreparedScoreHandoffTM2.Phase) | done (flip : Bool) | bad
instance : Inhabited Phase := ⟨.bad⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def machine : Phase → Stmt
  | .score (.done b) => .goto (fun _ => .done b)
  | .score p => relocate layout Phase.score (fun _ => .bad) (RecipePreparedScoreHandoffTM2.machine p)
  | .done _ | .bad => .halt

def liftBanks (s : RectangleGeometryTraceTM2.Stacks) : Stacks
  | .inl b => s b
  | .inr _ => []
def start (a b : K) (o : Receipt) (v : Register) (s : RectangleGeometryTraceTM2.Stacks) : Cfg :=
  let r := response a o
  ⟨some (.score (.score (.route a b r.head r.pair))),v,liftBanks s⟩
def outBank (flip : Bool) : Bank := slot (RecipePreparedScoreHandoffTM2.outputBank flip)
def output_symbols (flip : Bool) : Bool ≃ Alphabet (outBank flip) :=
  layout.symbols (RecipePreparedScoreHandoffTM2.outputBank flip)
def value (flip : Bool) (s : Stacks) : List Bool :=
  project layout s (RecipePreparedScoreHandoffTM2.outputBank flip)

private theorem score_code (p : RecipePreparedScoreHandoffTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipePreparedScoreHandoffTM2.machine p) v (project layout s)).l.isSome) :
    machine (.score p)=relocate layout Phase.score (fun _ => .bad) (RecipePreparedScoreHandoffTM2.machine p) := by
  cases p <;> first | rfl | cases h

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | score p =>
    cases p <;> first | (simp only [machine,relocate_calls];exact RecipePreparedScoreHandoffTM2.stack_calls _) |
      exact Nat.zero_le _
  | _ => exact Nat.zero_le _

instance finitePhase : Finite Phase := by
  let f : Phase → RecipePreparedScoreHandoffTM2.Phase ⊕ Bool ⊕ Unit
    | .score p => .inl p
    | .done b => .inr (.inl b)
    | .bad => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

theorem encoded_score {w k p q : ℕ} (hQ : q<2^w) (h1 : 1<2^w) (hr : k+1<2^w) (hp : p≤2^w)
    (B : Oracle) (x y : TourAction k p) (s : RectangleGeometryTraceTM2.Stacks)
    (hq : s RectangleGeometryTraceTM2.quantum=bits w q)
    (hx₁ : RectangleGeometryTraceTM2.scoreFirst s false=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction x)))
    (hx₂ : RectangleGeometryTraceTM2.scoreSecond s false=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction x)))
    (hy₁ : RectangleGeometryTraceTM2.scoreFirst s true=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction y)))
    (hy₂ : RectangleGeometryTraceTM2.scoreSecond s true=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction y)))
    (o : Receipt) (ho : receiptBits o=(trace x y).map (answerAt B)) (v : Register) :
    ∃ n≤RecipeTourTermScoreMachine.price w+7, ∃ f z,
      Ticks (TM2.step machine) n
        (start (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction x)))
          (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction y))) o v s)
        ⟨some (.done f),some f,z⟩ ∧ value f z=bits w (entry B q x y) := by
  let g (k : RecipePreparedScoreHandoffTM2.Prior) : List Bool :=
    project layout (liftBanks s) (.prior k)
  have gq : g (.geometry (.raw .q))=bits w q := by
    change List.map id (s RectangleGeometryTraceTM2.quantum)=_
    rw [List.map_id,hq]
  have gx₁ : g (.copies false .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction x)) := by
    change List.map id (RectangleGeometryTraceTM2.scoreFirst s false)=_
    rwa [List.map_id]
  have gx₂ : g (.copies false .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction x)) := by
    change List.map id (RectangleGeometryTraceTM2.scoreSecond s false)=_
    rwa [List.map_id]
  have gy₁ : g (.copies true .copyFirst)=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction y)) := by
    change List.map id (RectangleGeometryTraceTM2.scoreFirst s true)=_
    rwa [List.map_id]
  have gy₂ : g (.copies true .copySecond)=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction y)) := by
    change List.map id (RectangleGeometryTraceTM2.scoreSecond s true)=_
    rwa [List.map_id]
  obtain ⟨n,hn,f,banks,T,HT,_⟩ :=
    RecipePreparedScoreHandoffTM2.encoded_score_from_answers hQ h1 hr hp B x y g gq gx₁ gx₂ gy₁ gy₂
      (receiptModel o) ((model_bits o).trans ho) v
  have R : Related layout Phase.score (fun _ => .bad)
      (RecipePreparedScoreHandoffTM2.start g
        (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction x)))
        (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction y)))
        (RecipeTourTermScoreMachine.response (RecipeLabelMachine.encode w (rawAction x)) (receiptModel o)) v)
      (start (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction x)))
        (RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction y))) o v s) := by
    refine ⟨?_,rfl,?_⟩
    · unfold start
      rw [response_eq]
      rfl
    · funext k
      cases k <;> rfl
  obtain ⟨z,Z,ZP,_⟩ := StackActiveRelocate.active_to_next layout Phase.score (fun _ => .bad)
    RecipePreparedScoreHandoffTM2.machine machine score_code T R
  exact ⟨n+1,by omega,f,z,ConditionalTM2.ticks_join Z (ConditionalTM2.ticks_one rfl),
    (congrFun ZP _).trans HT⟩

end Patience.Orders.Query.RectangleReceiptScoreTM2
