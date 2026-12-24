module
public import Patience.OrdersRecipeTourIncrementTM2
public import Patience.OrdersRecipePairConditionalTM2

/-! # Actual columnRun on preserved physical input words.
The original conditional comparison decides whether the candidate owner
is returned unchanged or the actual add1 owner is returned. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourColumnTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Bank | group | candidate | firstTrial | one | out | saveL | saveR | rev | packet | trial
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase
  | compare (p : RecipePairConditionalTM2.Phase)
  | increment (p : RecipeTourIncrementTM2.Phase)
  | done (keep : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def cmpSlot : RecipePairConditionalTM2.Bank → Bank
  | .left => .candidate | .right => .group | .trial => .firstTrial | .out => .trial
  | .saveL => .saveL | .saveR => .saveR | .rev => .rev | .packet => .packet
def incSlot : RecipeTourIncrementTM2.Bank → Bank
  | .source => .candidate | .one => .one | .out => .out | .trial => .trial
  | .saveL => .saveL | .saveR => .saveR | .rev => .rev | .packet => .packet
def cmpLayout : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨cmpSlot,by intro a b h;cases a <;> cases b <;> simp_all [cmpSlot]⟩,fun _ => Equiv.refl Bool⟩
def incLayout : Layout RecipeTourIncrementTM2.Alphabet Alphabet :=
  ⟨⟨incSlot,by intro a b h;cases a <;> cases b <;> simp_all [incSlot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase
  | some true => .done true | some false => .increment (.literal (.take (.literal 1))) | none => .invalid
def machine : Phase → Stmt
  | .compare p => relocate cmpLayout Phase.compare next (RecipePairConditionalTM2.machine p)
  | .increment p => relocate incLayout Phase.increment (fun _ => .done false) (RecipeTourIncrementTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt
def owned (g j ft o out : List Bool) : Stacks
  | .group => g | .candidate => j | .firstTrial => ft | .one => o | .out => out | _ => []
def start (g j : List Bool) (v : Register) : Cfg := ⟨some (.compare (.packet (.left,false))),v,owned g j [] [] []⟩
def outputBank (b : Bool) : Bank := if b then .candidate else .out

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | compare p => rw [machine,relocate_calls]; exact RecipePairConditionalTM2.stack_calls p
  | increment p => rw [machine,relocate_calls]; exact RecipeTourIncrementTM2.stack_calls p
  | _ => exact Nat.zero_le _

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

theorem encoded_column {w g j : ℕ} (hg : g<2^w) (hj : j+1<2^w) (v : Register) :
    ∃ k≤RecipeTourColumnMachine.price w+3, ∃ b s,
      Ticks (TM2.step machine) k (start (bits w g) (bits w j) v) ⟨none,some b,s⟩ ∧
      s (outputBank b)=bits w (columnRun w g j).1 := by
  let G := bits w g
  let J := bits w j
  let T := bits w (conditional w j g).1.1
  have hj' : j<2^w := by omega
  obtain ⟨k,hk,t⟩ := RecipePairConditionalTM2.encoded_conditional hj' hg v
  obtain ⟨s,e,hp,hf⟩ := halt_to_next cmpLayout Phase.compare next
    RecipePairConditionalTM2.machine machine (fun _ => rfl) t (b := start G J v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned G J T [] [] := by
    apply framing cmpLayout (fun _ => rfl) hp
    · intro j; cases j <;> first | rfl | (simp [T,conditional_spec hj' hg]; rfl)
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .trial rfl)
  rw [es] at e
  by_cases h : g≤j
  · rw [decide_eq_true h] at e
    refine ⟨k+1,by unfold RecipeTourColumnMachine.price;omega,true,_,ticks_join e (ticks_one rfl),?_⟩
    simp [columnRun,conditional_spec hj' hg,h,outputBank,owned,J]
  · rw [decide_eq_false h] at e
    obtain ⟨l,hl,z,t'⟩ := RecipeTourIncrementTM2.encoded_increment hj (some false)
    obtain ⟨s',e',hp',hf'⟩ := halt_to_next incLayout Phase.increment (fun _ => Phase.done false)
      RecipeTourIncrementTM2.machine machine (fun _ => rfl) t'
      (b := ⟨some (next (some false)),some false,owned G J T [] []⟩) (by
        refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    have es' : s'=owned G J T (bits w 1) (bits w (j+1)) := by
      apply framing incLayout (fun _ => rfl) hp'
      · intro j; cases j <;> rfl
      · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj .one rfl) | exact False.elim (hj .out rfl)
    rw [es'] at e'
    refine ⟨k+l+1,by unfold RecipeTourColumnMachine.price;omega,false,_,ticks_join (ticks_join e e') (ticks_one rfl),?_⟩
    simp [columnRun,conditional_spec hj' hg,h,outputBank,owned,plus_spec hj]

end Patience.Orders.Query.RecipeTourColumnTM2
