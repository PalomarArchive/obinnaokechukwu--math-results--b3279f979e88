module
public import Patience.OrdersRecipeTourFirstMachine
public import Patience.OrdersRecipeTourEqualityTM2

/-! # Actual firstRun: literal one, full two-direction equality, literal
selected target. The input group remains in its physical owner. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourFirstTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Bank | group | one | out | firstTrial | secondTrial | saveL | saveR | rev | packet | unused
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase
  | literal (p : SpanWordTransformTM2.Phase)
  | compare (p : RecipeTourEqualityTM2.Phase)
  | emit (p : SpanWordTransformTM2.Phase)
  | done | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def litSlot (b : Bool) : SpanWordTransformTM2.Bank → Bank
  | .src => .group | .save => .saveL | .rev => .rev | .out => if b then .out else .one
def eqSlot : RecipeTourEqualityTM2.Bank → Bank
  | .left => .group | .right => .one | .firstTrial => .firstTrial | .secondTrial => .secondTrial
  | .saveL => .saveL | .saveR => .saveR | .rev => .rev | .packet => .packet | .unused => .unused
def litLayout (b : Bool) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot b,by intro a c h;cases b <;> cases a <;> cases c <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def eqLayout : Layout RecipeTourEqualityTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot,by intro a b h;cases a <;> cases b <;> simp_all [eqSlot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase
  | some b => .emit (.take (.literal (if b then 2 else 1))) | none => .invalid
def machine : Phase → Stmt
  | .literal p => relocate (litLayout false) Phase.literal (fun _ => .compare (.forward (.packet (.left,false)))) (SpanWordTransformTM2.machine p)
  | .compare p => relocate eqLayout Phase.compare next (RecipeTourEqualityTM2.machine p)
  | .emit p => relocate (litLayout true) Phase.emit (fun _ => .done) (SpanWordTransformTM2.machine p)
  | .done | .invalid => .halt
def owned (g one ft st out : List Bool) : Stacks
  | .group => g | .one => one | .firstTrial => ft | .secondTrial => st | .out => out | _ => []
def start (g : List Bool) (v : Register) : Cfg := ⟨some (.literal (.take (.literal 1))),v,owned g [] [] [] []⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | literal p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | compare p => rw [machine,relocate_calls]; exact RecipeTourEqualityTM2.stack_calls p
  | emit p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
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

theorem encoded_first {w g : ℕ} (hg : g<2^w) (h1 : 1<2^w) (v : Register) :
    ∃ k≤RecipeTourFirstMachine.price w+3, ∃ z, Ticks (TM2.step machine) k (start (bits w g) v)
      ⟨none,z,owned (bits w g) (bits w 1) (bits w (conditional w g 1).1.1)
        (bits w (conditional w 1 g).1.1) (bits w (firstRun w g).1)⟩ := by
  let G := bits w g
  let O := bits w 1
  let F := bits w (conditional w g 1).1.1
  let S := bits w (conditional w 1 g).1.1
  let b := (eqRun w g 1).1
  obtain ⟨k,hk,z,t⟩ := SpanWordTransformTM2.encoded_literal 1 G v
  rw [show G.length=w from bits_length ..] at hk t
  obtain ⟨s,e,hp,hf⟩ := halt_to_next (litLayout false) Phase.literal (fun _ => Phase.compare (.forward (.packet (.left,false))))
    SpanWordTransformTM2.machine machine (fun _ => rfl) t (b := start G v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned G O [] [] [] := by
    apply framing (litLayout false) (fun _ => rfl) hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es] at e
  obtain ⟨l,hl,t'⟩ := RecipeTourEqualityTM2.encoded_equality hg h1 z
  obtain ⟨s',e',hp',hf'⟩ := halt_to_next eqLayout Phase.compare next
    RecipeTourEqualityTM2.machine machine (fun _ => rfl) t'
    (b := ⟨some (.compare (.forward (.packet (.left,false)))),z,owned G O [] [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es' : s'=owned G O F S [] := by
    apply framing eqLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl)
  rw [es'] at e'
  obtain ⟨m,hm,z',t''⟩ := SpanWordTransformTM2.encoded_literal (if b then 2 else 1) G (some b)
  rw [show G.length=w from bits_length ..] at hm t''
  have hv : (if b then (2:Fin 32) else 1).val=(firstRun w g).1 := by
    change (if (eqRun w g 1).1 then (2:Fin 32) else 1).val=(if (eqRun w g 1).1 then 2 else 1)
    generalize (eqRun w g 1).1=k
    cases k <;> rfl
  rw [hv] at t''
  obtain ⟨s'',e'',hp'',hf''⟩ := halt_to_next (litLayout true) Phase.emit (fun _ => Phase.done)
    SpanWordTransformTM2.machine machine (fun _ => rfl) t''
    (b := ⟨some (next (some b)),some b,owned G O F S []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es'' : s''=owned G O F S (bits w (firstRun w g).1) := by
    apply framing (litLayout true) (fun _ => rfl) hp''
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf'' j hj]; cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es''] at e''
  exact ⟨k+l+m+1,by unfold RecipeTourFirstMachine.price; omega,z',ticks_join (ticks_join (ticks_join e e') e'') (ticks_one rfl)⟩

end Patience.Orders.Query.RecipeTourFirstTM2
