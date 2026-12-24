module
public import Patience.OrdersRecipeTourSuccessorChoice
public import Patience.OrdersRecipeTourReadFinite

/-! # The three actual successor tests retain all physical input owners. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourChoiceTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Register := Option Bool
inductive Kind | wrapJ | incI | keepI | wrapI deriving DecidableEq, Repr, Fintype
inductive Bank | leftInput | rightInput | zero | save | rev | test (n : Fin 3) (b : RecipePairConditionalTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | literal (p : SpanWordTransformTM2.Phase) | test (n : Fin 3) (p : RecipePairConditionalTM2.Phase)
  | done (k : Kind) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .leftInput | .save => .save | .rev => .rev | .out => .zero
def testSlot (n : Fin 3) : RecipePairConditionalTM2.Bank → Bank
  | .left => if n=2 then .leftInput else .zero
  | .right => if n=0 then .leftInput else .rightInput
  | b => .test n b
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h;cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def testLayout (n : Fin 3) : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨testSlot n,by intro a b h;fin_cases n <;> cases a <;> cases b <;> simp_all [testSlot]⟩,fun _ => Equiv.refl Bool⟩
def next (n : Fin 3) : Register → Phase
  | none => .invalid
  | some b => if n=0 then
      if b then .done .wrapJ else .test 1 (.packet (.left,false))
    else if n=1 then
      if b then .done .incI else .test 2 (.packet (.left,false))
    else .done (if b then .wrapI else .keepI)
def machine : Phase → Stmt
  | .literal p => relocate litLayout Phase.literal (fun _ => .test 0 (.packet (.left,false))) (SpanWordTransformTM2.machine p)
  | .test n p => relocate (testLayout n) (Phase.test n) (next n) (RecipePairConditionalTM2.machine p)
  | .done _ | .invalid => .halt

def owned (i j z : List Bool) (a : Fin 3 → List Bool) : Stacks
  | .leftInput => i | .rightInput => j | .zero => z | .test n .trial => a n | _ => []
def start (i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.literal (.take (.literal 0))),v,owned i j [] (fun _ => [])⟩
def selected (k : Kind) (s : Stacks) : RecipeTourSuccessorChoice.Choice :=
  match k with
  | .wrapJ => .wrapJ (s .rightInput)
  | .incI => .incrementI (s .leftInput)
  | .keepI => .keepI (s .leftInput)
  | .wrapI => .wrapI (s .leftInput)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | literal p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | test n p => rw [machine,relocate_calls];exact RecipePairConditionalTM2.stack_calls p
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

private theorem trial_run {w i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    (n : Fin 3) (a : Fin 3 → List Bool) (ha : a n=[]) (v : Register) :
    let l := if n=2 then i else 0
    let r := if n=0 then i else j
    let b := decide (r≤l)
    let t := bits w (if l<r then l else l-r)
    ∃ k≤21*w+12,
      Ticks (TM2.step machine) k
        ⟨some (.test n (.packet (.left,false))),v,owned (bits w i) (bits w j) (bits w 0) a⟩
        ⟨some (next n (some b)),some b,owned (bits w i) (bits w j) (bits w 0) (Function.update a n t)⟩ := by
  intro l r b t
  have hl : l<2^w := by dsimp [l];split <;> first | exact hi | positivity
  have hr : r<2^w := by dsimp [r];split <;> assumption
  obtain ⟨k,hk,e⟩ := RecipePairConditionalTM2.encoded_conditional hl hr v
  obtain ⟨s,e',hp,hf⟩ := halt_to_next (testLayout n) (Phase.test n) (next n)
    RecipePairConditionalTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.test n (.packet (.left,false))),v,owned (bits w i) (bits w j) (bits w 0) a⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)]
      fin_cases n <;> cases j <;> simp [testLayout,testSlot,RecipePairConditionalTM2.start,RecipePairConditionalTM2.owned,owned,l,r] <;> exact ha)
  have es : s=owned (bits w i) (bits w j) (bits w 0) (Function.update a n t) := by
    apply framing (testLayout n) (fun _ => rfl) hp
    · intro j;fin_cases n <;> cases j <;> simp [testLayout,testSlot,RecipePairConditionalTM2.owned,owned,l,r,t]
    · intro j hj;rw [hf j hj]
      cases j <;> try rfl
      rename_i m k
      cases k <;> try rfl
      by_cases he : m=n
      · subst m
        exact False.elim (hj .trial rfl)
      · simp [owned,Function.update,he]
  rw [es] at e'
  exact ⟨k,hk,e'⟩

theorem encoded_choice {w i j : ℕ} (hi : i<2^w) (hj : j<2^w) (v : Register) :
    ∃ k≤RecipeTourSuccessorChoice.price w+3, ∃ z kind s,
      Ticks (TM2.step machine) k (start (bits w i) (bits w j) v) ⟨some (.done kind),z,s⟩ ∧
      s .leftInput=bits w i ∧ s .rightInput=bits w j ∧ selected kind s=RecipeTourSuccessorChoice.sourceChoice w i j := by
  let I := bits w i
  let J := bits w j
  let Z := bits w 0
  let E : Fin 3 → List Bool := fun _ => []
  let A := Function.update E 0 (bits w (if 0 < i then 0 else 0-i))
  let B := Function.update A 1 (bits w (if 0 < j then 0 else 0-j))
  let C := Function.update B 2 (bits w (if i < j then i else i-j))
  have hz : 0<2^w := by positivity
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_literal 0 I v
  rw [show I.length=w from bits_length ..] at hk e
  obtain ⟨s,e',hp,hf⟩ := halt_to_next litLayout Phase.literal (fun _ => .test 0 (.packet (.left,false)))
    SpanWordTransformTM2.machine machine (fun _ => rfl) e (b := start I J v) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> rfl)
  have es : s=owned I J Z E := by
    apply framing litLayout (fun _ => rfl) hp
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | exact False.elim (hj .out rfl) | (rename_i m b; cases b <;> rfl)
  rw [es] at e'
  obtain ⟨l,hl,f⟩ := trial_run hi hj 0 E rfl z
  change Ticks (TM2.step machine) l _ ⟨some (next 0 (some (decide (i ≤ 0)))),some (decide (i ≤ 0)),owned I J Z A⟩ at f
  have c0 := conditional_spec hz hi
  have c1 := conditional_spec hz hj
  have c2 := conditional_spec hi hj
  by_cases h0 : i ≤ 0
  · simp [h0,next] at f
    refine ⟨k+l,by unfold RecipeTourSuccessorChoice.price;omega,_,.wrapJ,_,ticks_join e' f,rfl,rfl,?_⟩
    simp [selected,owned,RecipeTourSuccessorChoice.sourceChoice,c0,h0,J]
  · simp [h0,next] at f
    obtain ⟨m,hm,g⟩ := trial_run hi hj 1 A (by simp [A,E]) (some false)
    change Ticks (TM2.step machine) m _ ⟨some (next 1 (some (decide (j ≤ 0)))),some (decide (j ≤ 0)),owned I J Z B⟩ at g
    by_cases h1 : j ≤ 0
    · simp [next,h1] at g
      refine ⟨k+l+m,by unfold RecipeTourSuccessorChoice.price;omega,_,.incI,_,ticks_join (ticks_join e' f) g,rfl,rfl,?_⟩
      simp [selected,owned,RecipeTourSuccessorChoice.sourceChoice,c0,c1,h0,h1,I]
    · simp [next,h1] at g
      obtain ⟨p,hp',q⟩ := trial_run hi hj 2 B (by simp [B,A,E]) (some false)
      change Ticks (TM2.step machine) p _ ⟨some (next 2 (some (decide (j ≤ i)))),some (decide (j ≤ i)),owned I J Z C⟩ at q
      by_cases h2 : j ≤ i
      · simp [next,h2] at q
        refine ⟨k+l+m+p,by unfold RecipeTourSuccessorChoice.price;omega,_,.wrapI,_,ticks_join (ticks_join (ticks_join e' f) g) q,rfl,rfl,?_⟩
        simp [selected,owned,RecipeTourSuccessorChoice.sourceChoice,c0,c1,c2,h0,h1,h2,I]
      · simp [next,h2] at q
        refine ⟨k+l+m+p,by unfold RecipeTourSuccessorChoice.price;omega,_,.keepI,_,ticks_join (ticks_join (ticks_join e' f) g) q,rfl,rfl,?_⟩
        simp [selected,owned,RecipeTourSuccessorChoice.sourceChoice,c0,c1,c2,h0,h1,h2,I]

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipeTourChoiceTM2
