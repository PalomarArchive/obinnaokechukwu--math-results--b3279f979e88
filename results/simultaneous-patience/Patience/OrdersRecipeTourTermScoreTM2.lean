module
public import Patience.OrdersRecipeTourBodyScoreTM2
public import Patience.OrdersRecipeTourTermScoreMachine

/-! # Actual source term scoring after finite answer receipt.
The body selector runs on stored score labels. The quantum is physically
transformed to the selected literal or preserved word, and the complement
branch uses the original saturating subtraction. The finite complement flag
selects the terminal owner; no output word is copied by a handoff. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourTermScoreTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev K := RecipeLabelTM2.Kind
abbrev Kind := RecipeTourBodyScoreMachine.Kind
abbrev Response := RecipeTourBodyScoreMachine.Response
abbrev Spent := RecipePreparedReadController.Spent
inductive Bank | body (b : RecipeTourBodyScoreTM2.Bank) | quantum | value | trial | out | saveL | saveR | rev | packet
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeTourBodyScoreTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | route (x y : K) (head : Bool) (pair : Option (Bool × Bool))
  | body (flip : Bool) (p : RecipeTourBodyScoreTM2.Phase)
  | emit (flip : Bool) (p : SpanWordTransformTM2.Phase)
  | subtract (p : RecipeBinaryPairArithmeticTM2.Phase)
  | done (flip : Bool)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def bodyLayout : Layout RecipeTourBodyScoreTM2.Alphabet Alphabet :=
  ⟨⟨Bank.body,fun _ _ h => Bank.body.inj h⟩,fun _ => Equiv.refl Bool⟩
def emitSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .quantum | .save => .saveL | .rev => .rev | .out => .value
def subSlot : RecipeBinaryPairArithmeticTM2.Bank → Bank
  | .left => .quantum | .right => .value | .trial => .trial | .out => .out
  | .saveL => .saveL | .saveR => .saveR | .rev => .rev | .packet => .packet
def emitLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨emitSlot,by intro a b h; cases a <;> cases b <;> simp_all [emitSlot]⟩,fun _ => Equiv.refl Bool⟩
def subLayout : Layout RecipeBinaryPairArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h; cases a <;> cases b <;> simp_all [subSlot]⟩,fun _ => Equiv.refl Bool⟩

def row : K → Bool → Bool
  | .outside,_ | .pad,_ => false | .grid,b => !b | _,_ => true
def column : K → Bool
  | .outside | .pin | .pad => false | _ => true
def flip (x y : K) (h : Bool) : Bool := row x h != column y
def next (f : Bool) (r : Register) : Phase :=
  .emit f (.take (RecipeTourTermScoreMachine.transform (RecipeTourBodyScoreTM2.kindOf r)))
def nextEmit : Bool → Phase
  | true => .subtract (.packet .minus (.left,false))
  | false => .done false
def machine : Phase → Stmt
  | .route x y h a => .goto (fun _ => .body (flip x y h) (.route x y h a))
  | .body f p => relocate bodyLayout (Phase.body f) (next f) (RecipeTourBodyScoreTM2.machine p)
  | .emit f p => relocate emitLayout (Phase.emit f) (fun _ => nextEmit f) (SpanWordTransformTM2.machine p)
  | .subtract p => relocate subLayout Phase.subtract (fun _ => .done true) (RecipeBinaryPairArithmeticTM2.machine p)
  | .done f => .load (fun _ => some f) .halt

def owned (body : RecipeTourBodyScoreTM2.Stacks) (q value trial out : List Bool) : Stacks
  | .body b => body b | .quantum => q | .value => value | .trial => trial | .out => out | _ => []
def start (q : List Bool) (x y : RecipeLabelMachine.Encoded) (a : Response) (v : Register) : Cfg :=
  ⟨some (.route (RecipeActionCopyTM2.kind x) (RecipeActionCopyTM2.kind y) a.head a.pair),v,
    owned (RecipeTourBodyScoreTM2.owned x y [] [] [] [] []) q [] [] []⟩
def outputBank (f : Bool) : Bank := if f then .out else .value

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | body f p => rw [machine,relocate_calls]; exact RecipeTourBodyScoreTM2.stack_calls p
  | emit f p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | subtract p => rw [machine,relocate_calls]; exact RecipeBinaryPairArithmeticTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem link {K L : Type} [DecidableEq K]
    (e : Layout (fun _ : K => Bool) Alphabet) (he : ∀ k,e.symbols k=Equiv.refl Bool)
    (tag : L → Phase) (next : Register → Phase)
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    (hc : ∀ p,machine (tag p)=relocate e tag next (child p))
    {n : ℕ} {a : TM2.Cfg (fun _ : K => Bool) L Register} {v : Register} {t : K → List Bool}
    (h : Ticks (TM2.step child) n a ⟨none,v,t⟩)
    {b : Cfg} (hb : Related e tag next a b) (s : Stacks)
    (hs : ∀ j,t j=s (e.slot j)) (hf : ∀ j,(∀ i,j≠e.slot i)→b.stk j=s j) :
    Ticks (TM2.step machine) n b ⟨some (next v),v,s⟩ := by
  obtain ⟨u,hu,hp,hfr⟩ := halt_to_next e tag next child machine hc h hb
  have ee : u=s := by
    funext j
    by_cases hj : ∃ i,j=e.slot i
    · obtain ⟨i,rfl⟩ := hj
      have hh := congrFun hp i
      rw [view e he] at hh
      exact hh.trans (hs i)
    · exact (hfr j (fun i eq => hj ⟨i,eq⟩)).trans (hf j (fun i eq => hj ⟨i,eq⟩))
  rwa [ee] at hu

theorem row_spec (x : RecipeLabelMachine.Encoded) (b : Bool) :
    row (RecipeActionCopyTM2.kind x) b=RecipeTourTermScoreMachine.row x b := by cases x <;> rfl
theorem column_spec (x : RecipeLabelMachine.Encoded) :
    column (RecipeActionCopyTM2.kind x)=RecipeTourTermScoreMachine.column x := by cases x <;> rfl

theorem encoded_termRun {w q : ℕ} (x y : RawAction) (s : Spent)
    (hq : q<2^w) (h1 : 1<2^w)
    (hx : RecipeTourBodyScoreMachine.fits w x) (hy : RecipeTourBodyScoreMachine.fits w y) (v : Register) :
    ∃ k≤RecipeTourTermScoreMachine.price w+6, ∃ f banks,
      Ticks (TM2.step machine) k (start (bits w q) (RecipeLabelMachine.encode w x)
        (RecipeLabelMachine.encode w y) (RecipeTourTermScoreMachine.response (RecipeLabelMachine.encode w x) s) v)
        ⟨none,some f,banks⟩ ∧
      banks (outputBank f)=bits w (termRun w q x y s.bits).1 := by
  let X := RecipeLabelMachine.encode w x
  let Y := RecipeLabelMachine.encode w y
  let Q := bits w q
  let a := RecipeTourTermScoreMachine.response X s
  let f := flip (RecipeActionCopyTM2.kind X) (RecipeActionCopyTM2.kind Y) a.head
  let kind := RecipeTourBodyScoreMachine.sourceKind w x y a
  let B := bits w (kind.value q)
  let s0 := owned (RecipeTourBodyScoreTM2.owned X Y [] [] [] [] []) Q [] [] []
  obtain ⟨k,hk,body,t⟩ := RecipeTourBodyScoreTM2.encoded_body_halt x y hx hy a v
  let s1 := owned body Q [] [] []
  let s2 := owned body Q B [] []
  have e := link bodyLayout (fun _ => rfl) (Phase.body f) (next f)
    RecipeTourBodyScoreTM2.machine (fun _ => rfl) t
    (b := ⟨some (.body f (.route (RecipeActionCopyTM2.kind X) (RecipeActionCopyTM2.kind Y) a.head a.pair)),v,s0⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s1 (by intro j; rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj _ rfl))
  have hmode : SpanWordTransformMachine.word (RecipeTourTermScoreMachine.transform kind) Q=B := by
    change SpanWordTransformMachine.word (RecipeTourTermScoreMachine.transform kind) Q=bits w (kind.value q)
    cases kind <;> simp [RecipeTourTermScoreMachine.transform,RecipeTourBodyScoreMachine.Kind.value,Q,bits_length,
      SpanWordTransformMachine.word_literal,SpanWordTransformMachine.word_mask_true]
  obtain ⟨l,hl,z,t'⟩ := SpanWordTransformTM2.encoded_transform (RecipeTourTermScoreMachine.transform kind) Q (RecipeTourBodyScoreTM2.kindReg kind)
  rw [hmode] at t'
  have e' := link emitLayout (fun _ => rfl) (Phase.emit f) (fun _ => nextEmit f)
    SpanWordTransformTM2.machine (fun _ => rfl) t'
    (b := ⟨some (.emit f (.take (RecipeTourTermScoreMachine.transform kind))),RecipeTourBodyScoreTM2.kindReg kind,s1⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s2 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  have ere : next f (RecipeTourBodyScoreTM2.kindReg kind)=.emit f (.take (RecipeTourTermScoreMachine.transform kind)) := by
    unfold next; rw [RecipeTourBodyScoreTM2.kind_decode]
  rw [ere] at e
  have base := ticks_join (ticks_join (ticks_one (show TM2.step machine (start Q X Y a v)=
    some ⟨some (.body f (.route (RecipeActionCopyTM2.kind X) (RecipeActionCopyTM2.kind Y) a.head a.pair)),v,s0⟩ from rfl)) e) e'
  have hval : kind.value q=(bodyRun w q x y (s.bits.headD false) (responseTail x s.bits)).1 := by
    unfold kind a X
    rw [RecipeTourTermScoreMachine.response_spec]
    exact RecipeTourBodyScoreMachine.bodyEq w q x y _ _
  have hfit : kind.value q<2^w := by cases kind <;> simp [RecipeTourBodyScoreMachine.Kind.value,hq,h1]
  have hbit : a.head=s.bits.headD false := by unfold a X; rw [RecipeTourTermScoreMachine.response_spec]; rfl
  have hout : (termRun w q x y s.bits).1=(if f then q-kind.value q else kind.value q) := by
    unfold termRun
    simp only [←hval,minusW_spec hq hfit]
    unfold f flip
    rw [row_spec,column_spec,hbit,RecipeTourTermScoreMachine.row_spec,RecipeTourTermScoreMachine.column_spec]
    cases (rowBit x (s.bits.headD false)) <;> cases columnBit y <;> rfl
  simp [Q,bits_length,SpanWordTransformMachine.price] at hl
  by_cases hf : f=true
  · rw [hf] at base
    obtain ⟨j,hj,z',t''⟩ := RecipeBinaryPairArithmeticTM2.encoded_minus hq hfit z
    let s3 := owned body Q B (bits w (if q<kind.value q then q else q-kind.value q)) (bits w (q-kind.value q))
    have e'' := link subLayout (fun _ => rfl) Phase.subtract (fun _ => Phase.done true)
      RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t''
      (b := ⟨some (nextEmit true),z,s2⟩)
      (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
      s3 (by intro j; cases j <;> rfl)
      (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl) | exact False.elim (hj .out rfl))
    refine ⟨1+k+l+j+1,by unfold RecipeTourTermScoreMachine.price;omega,true,s3,
      ticks_join (ticks_join base e'') (ticks_one rfl),?_⟩
    rw [hout,hf]; rfl
  · have hf' := Bool.eq_false_of_not_eq_true hf
    rw [hf'] at base
    refine ⟨1+k+l+1,by unfold RecipeTourTermScoreMachine.price;omega,false,s2,
      ticks_join base (ticks_one rfl),?_⟩
    rw [hout,hf']; rfl

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipeTourTermScoreTM2
