module
public import Patience.OrdersRecipeTourBodyScoreMachine
public import Patience.OrdersRecipeTourEqualityTM2
public import Patience.OrdersRecipeActionCopyTM2

/-! # Actual source body selector with finite oracle receipt flags.
Every tested address follows the source two-directional equality machine.
The pin-grid path physically writes the width-matched zero before the
original row and group tests. No integer comparisons are free. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourBodyScoreTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev K := RecipeLabelTM2.Kind
abbrev Kind := RecipeTourBodyScoreMachine.Kind
abbrev Response := RecipeTourBodyScoreMachine.Response
inductive Bank | leftFirst | leftSecond | rightFirst | rightSecond | zero | firstTrial | secondTrial |
  laterFirst | laterSecond | saveL | saveR | rev | packet | unused
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeTourEqualityTM2.Register
abbrev Stacks := Bank → List Bool
inductive Mode
  | groups (a : Option (Bool × Bool)) | rows | singleGrid | singlePad | pinRow | pinGroup (b : Bool)
deriving DecidableEq, Repr, Fintype
inductive Phase
  | route (x y : K) (head : Bool) (pair : Option (Bool × Bool))
  | equal (m : Mode) (p : RecipeTourEqualityTM2.Phase)
  | literal (p : SpanWordTransformTM2.Phase)
  | done (k : Kind) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def left : Mode → Bank
  | .groups _ | .singleGrid => .leftSecond
  | .rows | .singlePad => .leftFirst
  | .pinRow => .rightFirst | .pinGroup _ => .rightSecond
def right : Mode → Bank
  | .groups _ => .rightSecond | .rows | .singleGrid | .singlePad => .rightFirst
  | .pinRow => .zero | .pinGroup _ => .leftFirst
def trial1 : Mode → Bank
  | .rows | .pinGroup _ => .laterFirst | _ => .firstTrial
def trial2 : Mode → Bank
  | .rows | .pinGroup _ => .laterSecond | _ => .secondTrial

def eqSlot (m : Mode) : RecipeTourEqualityTM2.Bank → Bank
  | .left => left m | .right => right m | .firstTrial => trial1 m | .secondTrial => trial2 m
  | .saveL => .saveL | .saveR => .saveR | .rev => .rev | .packet => .packet | .unused => .unused
def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .rightFirst | .save => .saveL | .rev => .rev | .out => .zero

def eqLayout (m : Mode) : Layout RecipeTourEqualityTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot m,by intro a b h; cases m <;> cases a <;> cases b <;> simp_all [eqSlot,left,right,trial1,trial2]⟩,fun _ => Equiv.refl Bool⟩
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h; cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def eqStart (m : Mode) : Phase := .equal m (.forward (.packet (.left,false)))
def next : Mode → Register → Phase
  | .groups _,some true => eqStart .rows
  | .groups a,some false => .done (RecipeTourBodyScoreMachine.different a)
  | .pinRow,some b => eqStart (.pinGroup b)
  | .pinGroup b,some c => .done (RecipeTourBodyScoreMachine.asKind (b && c))
  | _,some b => .done (RecipeTourBodyScoreMachine.asKind b)
  | _,none => .invalid
def route : K → K → Bool → Option (Bool × Bool) → Phase
  | .left,.left,_,_ | .left,.pin,_,_ | .left,.pad,_,_ | .right,.right,_,_ | .pad,.right,_,_ => .done .one
  | .grid,.grid,_,a => eqStart (.groups a)
  | .grid,.pin,_,_ => eqStart .singleGrid
  | .pad,.pad,_,_ => eqStart .singlePad
  | .grid,.right,b,_ => .done (RecipeTourBodyScoreMachine.asKind b)
  | .pin,.grid,_,_ => .literal (.take (.literal 0))
  | _,_,_,_ => .done .zero
def kindReg : Kind → Register | .zero => none | .one => some false | .quantum => some true
def kindOf : Register → Kind | none => .zero | some false => .one | some true => .quantum

theorem kind_decode (k : Kind) : kindOf (kindReg k)=k := by cases k <;> rfl

def machine : Phase → Stmt
  | .route x y h a => .goto (fun _ => route x y h a)
  | .equal m p => relocate (eqLayout m) (Phase.equal m) (next m) (RecipeTourEqualityTM2.machine p)
  | .literal p => relocate litLayout Phase.literal (fun _ => eqStart .pinRow) (SpanWordTransformTM2.machine p)
  | .done k => .load (fun _ => kindReg k) .halt
  | .invalid => .halt

def owned (x y : RecipeLabelMachine.Encoded) (zero f s f' s' : List Bool) : Stacks
  | .leftFirst => RecipeActionCopyTM2.first x | .leftSecond => RecipeActionCopyTM2.second x
  | .rightFirst => RecipeActionCopyTM2.first y | .rightSecond => RecipeActionCopyTM2.second y
  | .zero => zero | .firstTrial => f | .secondTrial => s | .laterFirst => f' | .laterSecond => s'
  | _ => []
def start (x y : RecipeLabelMachine.Encoded) (a : Response) (v : Register) : Cfg :=
  ⟨some (.route (RecipeActionCopyTM2.kind x) (RecipeActionCopyTM2.kind y) a.head a.pair),v,owned x y [] [] [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | equal m p => rw [machine,relocate_calls]; exact RecipeTourEqualityTM2.stack_calls p
  | literal p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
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

def trial (u x y : ℕ) := bits u (conditional u x y).1.1

private theorem equality_run (m : Mode) {w x y : ℕ} (hx : x<2^w) (hy : y<2^w)
    (v : Register) (s : Stacks)
    (h0 : project (eqLayout m) s=(RecipeTourEqualityTM2.start (bits w x) (bits w y) v).stk)
    (t : Stacks)
    (h1 : ∀ j, RecipeTourEqualityTM2.owned (bits w x) (bits w y) (trial w x y) (trial w y x) j=t (eqSlot m j))
    (h2 : ∀ j,(∀ b,j≠(eqLayout m).slot b)→s j=t j) :
    ∃ k≤42*w+25, Ticks (TM2.step machine) k ⟨some (eqStart m),v,s⟩
      ⟨some (next m (some (eqRun w x y).1)),some (eqRun w x y).1,t⟩ := by
  obtain ⟨k,hk,h⟩ := RecipeTourEqualityTM2.encoded_equality hx hy v
  exact ⟨k,hk,link (eqLayout m) (fun _ => rfl) (Phase.equal m) (next m)
    RecipeTourEqualityTM2.machine (fun _ => rfl) h ⟨rfl,rfl,h0⟩ t h1 h2⟩

theorem encoded_grid {w x g y h : ℕ} (hx : x<2^w) (hg : g<2^w) (hy : y<2^w) (hh : h<2^w)
    (a : Response) (v : Register) :
    ∃ k≤84*w+51, ∃ z s,
      Ticks (TM2.step machine) k (start (.grid (bits w x) (bits w g)) (.grid (bits w y) (bits w h)) a v)
        ⟨some (.done (if (eqRun w g h).1 then RecipeTourBodyScoreMachine.asKind (eqRun w x y).1
          else RecipeTourBodyScoreMachine.different a.pair)),z,s⟩ := by
  let X := RecipeLabelMachine.Encoded.grid (bits w x) (bits w g)
  let Y := RecipeLabelMachine.Encoded.grid (bits w y) (bits w h)
  let s0 := owned X Y [] [] [] [] []
  let s1 := owned X Y [] (trial w g h) (trial w h g) [] []
  let s2 := owned X Y [] (trial w g h) (trial w h g) (trial w x y) (trial w y x)
  obtain ⟨k,t,ht⟩ := equality_run (.groups a.pair) hg hh v s0
    (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s1
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  by_cases e : (eqRun w g h).1=true
  · rw [e] at ht
    obtain ⟨l,hl,h'⟩ := equality_run .rows hx hy (some true) s1
      (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s2
      (by intro j; cases j <;> rfl)
      (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
    refine ⟨1+k+l,by omega,some (eqRun w x y).1,s2,?_⟩
    simp only [e,ite_true]
    exact ticks_join (ticks_join (ticks_one rfl) ht) h'
  · have ef := Bool.eq_false_of_not_eq_true e
    rw [ef] at ht
    refine ⟨1+k,by omega,some false,s1,?_⟩
    simp only [ef,Bool.false_eq_true,ite_false]
    exact ticks_join (ticks_one rfl) ht

theorem encoded_grid_pin {w x g h : ℕ} (hg : g<2^w) (hh : h<2^w) (a : Response) (v : Register) :
    ∃ k≤42*w+26, ∃ z s, Ticks (TM2.step machine) k
      (start (.grid (bits w x) (bits w g)) (.pin (bits w h)) a v)
      ⟨some (.done (RecipeTourBodyScoreMachine.asKind (eqRun w g h).1)),z,s⟩ := by
  let X := RecipeLabelMachine.Encoded.grid (bits w x) (bits w g)
  let Y := RecipeLabelMachine.Encoded.pin (bits w h)
  let s0 := owned X Y [] [] [] [] []
  let s1 := owned X Y [] (trial w g h) (trial w h g) [] []
  obtain ⟨k,hk,t⟩ := equality_run .singleGrid hg hh v s0
    (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s1
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  exact ⟨1+k,by omega,some (eqRun w g h).1,s1,ticks_join (ticks_one rfl) t⟩

theorem encoded_pad_pad {w g h : ℕ} (hg : g<2^w) (hh : h<2^w) (a : Response) (v : Register) :
    ∃ k≤42*w+26, ∃ z s, Ticks (TM2.step machine) k
      (start (.pad (bits w g)) (.pad (bits w h)) a v)
      ⟨some (.done (RecipeTourBodyScoreMachine.asKind (eqRun w g h).1)),z,s⟩ := by
  let X := RecipeLabelMachine.Encoded.pad (bits w g)
  let Y := RecipeLabelMachine.Encoded.pad (bits w h)
  let s0 := owned X Y [] [] [] [] []
  let s1 := owned X Y [] (trial w g h) (trial w h g) [] []
  obtain ⟨k,hk,t⟩ := equality_run .singlePad hg hh v s0
    (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s1
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  exact ⟨1+k,by omega,some (eqRun w g h).1,s1,ticks_join (ticks_one rfl) t⟩

theorem encoded_pin_grid {w g x h : ℕ} (hg : g<2^w) (hx : x<2^w) (hh : h<2^w) (a : Response) (v : Register) :
    ∃ k≤91*w+55, ∃ z s, Ticks (TM2.step machine) k
      (start (.pin (bits w g)) (.grid (bits w x) (bits w h)) a v)
      ⟨some (.done (RecipeTourBodyScoreMachine.asKind ((eqRun w x 0).1 && (eqRun w h g).1))),z,s⟩ := by
  let X := RecipeLabelMachine.Encoded.pin (bits w g)
  let Y := RecipeLabelMachine.Encoded.grid (bits w x) (bits w h)
  let s0 := owned X Y [] [] [] [] []
  let s1 := owned X Y (bits w 0) [] [] [] []
  let s2 := owned X Y (bits w 0) (trial w x 0) (trial w 0 x) [] []
  let s3 := owned X Y (bits w 0) (trial w x 0) (trial w 0 x) (trial w h g) (trial w g h)
  obtain ⟨k,hk,z,t⟩ := SpanWordTransformTM2.encoded_literal 0 (bits w x) v
  rw [bits_length] at t hk
  have e := link litLayout (fun _ => rfl) Phase.literal (fun _ => eqStart .pinRow)
    SpanWordTransformTM2.machine (fun _ => rfl) t
    (b := ⟨some (.literal (.take (.literal 0))),v,s0⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s1 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  obtain ⟨l,hl,t'⟩ := equality_run .pinRow hx (by positivity : 0<2^w) z s1
    (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s2
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  obtain ⟨j,hj,t''⟩ := equality_run (.pinGroup (eqRun w x 0).1) hh hg (some (eqRun w x 0).1) s2
    (by funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s3
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  exact ⟨1+k+l+j,by omega,some (eqRun w h g).1,s3,ticks_join (ticks_join (ticks_join (ticks_one rfl) e) t') t''⟩

theorem encoded_body {w : ℕ} (x y : RawAction)
    (hx : RecipeTourBodyScoreMachine.fits w x) (hy : RecipeTourBodyScoreMachine.fits w y)
    (a : Response) (v : Register) :
    ∃ k≤RecipeTourBodyScoreMachine.price w+3, ∃ z s,
      Ticks (TM2.step machine) k (start (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) a v)
        ⟨some (.done (RecipeTourBodyScoreMachine.sourceKind w x y a)),z,s⟩ := by
  cases x <;> cases y
  all_goals try exact ⟨1,by unfold RecipeTourBodyScoreMachine.price;omega,v,_,ticks_one rfl⟩
  · obtain ⟨k,hk,z,s,t⟩ := encoded_grid hx.1 hx.2 hy.1 hy.2 a v
    exact ⟨k,by unfold RecipeTourBodyScoreMachine.price;omega,z,s,t⟩
  · obtain ⟨k,hk,z,s,t⟩ := encoded_grid_pin hx.2 hy a v
    exact ⟨k,by unfold RecipeTourBodyScoreMachine.price;omega,z,s,t⟩
  · obtain ⟨k,hk,z,s,t⟩ := encoded_pin_grid hx hy.1 hy.2 a v
    exact ⟨k,by unfold RecipeTourBodyScoreMachine.price;omega,z,s,t⟩
  · obtain ⟨k,hk,z,s,t⟩ := encoded_pad_pad hx hy a v
    exact ⟨k,by unfold RecipeTourBodyScoreMachine.price;omega,z,s,t⟩

theorem encoded_body_halt {w : ℕ} (x y : RawAction)
    (hx : RecipeTourBodyScoreMachine.fits w x) (hy : RecipeTourBodyScoreMachine.fits w y)
    (a : Response) (v : Register) :
    ∃ k≤RecipeTourBodyScoreMachine.price w+4, ∃ s,
      Ticks (TM2.step machine) k (start (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) a v)
        ⟨none,kindReg (RecipeTourBodyScoreMachine.sourceKind w x y a),s⟩ := by
  obtain ⟨k,hk,z,s,t⟩ := encoded_body x y hx hy a v
  exact ⟨k+1,by omega,s,ticks_join t (ticks_one rfl)⟩

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipeTourBodyScoreTM2
