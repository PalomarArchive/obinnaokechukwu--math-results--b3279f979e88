module
public import Patience.OrdersRecipeTourWrapMachine
public import Patience.OrdersRecipeTourReadFinite

/-! # Source wrapRun: add1, two equality tests, and a paid literal zero on wrap. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourWrapTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Register := Option Bool
inductive Bank | order | inc (b : RecipeTourIncrementTM2.Bank) | eq (b : RecipeTourEqualityTM2.Bank) | zero (b : SpanWordTransformTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | increment (p : RecipeTourIncrementTM2.Phase) | compare (p : RecipeTourEqualityTM2.Phase)
  | literal (p : SpanWordTransformTM2.Phase) | done (wrap : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def eqSlot : RecipeTourEqualityTM2.Bank → Bank
  | .left => .inc .out | .right => .order | b => .eq b
def zeroSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .inc .out | b => .zero b
def incLayout : Layout RecipeTourIncrementTM2.Alphabet Alphabet :=
  ⟨⟨Bank.inc,fun _ _ h => Bank.inc.inj h⟩,fun _ => Equiv.refl Bool⟩
def eqLayout : Layout RecipeTourEqualityTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot,by intro a b h;cases a <;> cases b <;> simp_all [eqSlot]⟩,fun _ => Equiv.refl Bool⟩
def zeroLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨zeroSlot,by intro a b h;cases a <;> cases b <;> simp_all [zeroSlot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase
  | some true => .literal (.take (.literal 0)) | some false => .done false | none => .invalid
def machine : Phase → Stmt
  | .increment p => relocate incLayout Phase.increment (fun _ => .compare (.forward (.packet (.left,false)))) (RecipeTourIncrementTM2.machine p)
  | .compare p => relocate eqLayout Phase.compare next (RecipeTourEqualityTM2.machine p)
  | .literal p => relocate zeroLayout Phase.literal (fun _ => .done true) (SpanWordTransformTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt
def owned (r : List Bool) (i : RecipeTourIncrementTM2.Stacks) (a b z : List Bool) : Stacks
  | .order => r | .inc k => i k | .eq .firstTrial => a | .eq .secondTrial => b | .zero .out => z | _ => []
def start (r x : List Bool) (v : Register) : Cfg :=
  ⟨some (.increment (.literal (.take (.literal 1)))),v,owned r (RecipeTourIncrementTM2.owned x [] []) [] [] []⟩
def outputBank (b : Bool) : Bank := if b then .zero .out else .inc .out

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | increment p => rw [machine,relocate_calls]; exact RecipeTourIncrementTM2.stack_calls p
  | compare p => rw [machine,relocate_calls]; exact RecipeTourEqualityTM2.stack_calls p
  | literal p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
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

theorem encoded_wrap {w r x : ℕ} (hr : r<2^w) (hx : x+1<2^w) (v : Register) :
    ∃ k≤RecipeTourWrapMachine.price w+4, ∃ b s,
      Ticks (TM2.step machine) k (start (bits w r) (bits w x) v) ⟨none,some b,s⟩ ∧
      s .order=bits w r ∧ s (outputBank b)=bits w (wrapRun w r x).1 := by
  let R := bits w r
  let X := bits w x
  let I := bits w (x+1)
  let F := bits w (conditional w (x+1) r).1.1
  let S := bits w (conditional w r (x+1)).1.1
  let inc := RecipeTourIncrementTM2.owned X (bits w 1) I
  let b := (eqRun w (x+1) r).1
  obtain ⟨k,hk,z,t⟩ := RecipeTourIncrementTM2.encoded_increment hx v
  obtain ⟨s,e,hp,hf⟩ := halt_to_next incLayout Phase.increment (fun _ => .compare (.forward (.packet (.left,false))))
    RecipeTourIncrementTM2.machine machine (fun _ => rfl) t (b := start R X v) (by
      refine ⟨rfl,rfl,?_⟩; funext j;rw [view _ (fun _ => rfl)];rfl)
  have es : s=owned R inc [] [] [] := by
    apply framing incLayout (fun _ => rfl) hp
    · intro j; rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj _ rfl) | (rename_i k; cases k <;> rfl)
  rw [es] at e
  obtain ⟨l,hl,t'⟩ := RecipeTourEqualityTM2.encoded_equality hx hr z
  obtain ⟨s',e',hp',hf'⟩ := halt_to_next eqLayout Phase.compare next
    RecipeTourEqualityTM2.machine machine (fun _ => rfl) t'
    (b := ⟨some (.compare (.forward (.packet (.left,false)))),z,owned R inc [] [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j;rw [view _ (fun _ => rfl)];cases j <;> rfl)
  have es' : s'=owned R inc F S [] := by
    apply framing eqLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj];cases j <;> first | rfl | (rename_i k; cases k <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  rw [es'] at e'
  have hout : (wrapRun w r x).1=if b then 0 else x+1 := by simp [wrapRun,plus_spec hx,b]
  cases hb : b with
  | false =>
    have step' : TM2.step machine ⟨some (next (some b)),some b,owned R inc F S []⟩ =
        some ⟨none,some false,owned R inc F S []⟩ := by rw [hb];rfl
    refine ⟨k+l+1,by unfold RecipeTourWrapMachine.price;omega,false,_,ticks_join (ticks_join e e') (ticks_one step'),rfl,?_⟩
    simp [hout,hb,outputBank,owned,inc,I,RecipeTourIncrementTM2.owned]
  | true =>
    obtain ⟨m,hm,z',t''⟩ := SpanWordTransformTM2.encoded_literal 0 I (some b)
    rw [show I.length=w from bits_length ..] at hm t''
    obtain ⟨s'',e'',hp'',hf''⟩ := halt_to_next zeroLayout Phase.literal (fun _ => .done true)
      SpanWordTransformTM2.machine machine (fun _ => rfl) t''
      (b := ⟨some (next (some b)),some b,owned R inc F S []⟩) (by
        refine ⟨by rw [hb];rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> rfl)
    have hr' : s'' .order=R := hf'' .order (by intro j;cases j <;> decide)
    have ho' : s'' (.zero .out)=bits w 0 := by
      have h := congrFun hp'' SpanWordTransformTM2.Bank.out
      rw [view _ (fun _ => rfl)] at h
      exact h
    refine ⟨k+l+m+1,by unfold RecipeTourWrapMachine.price;omega,true,s'',?_,hr',?_⟩
    · exact ticks_join (ticks_join (ticks_join e e') e'') (ticks_one rfl)
    · simpa [outputBank,hout,hb] using ho'

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipeTourWrapTM2
