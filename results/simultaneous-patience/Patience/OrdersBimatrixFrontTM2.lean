module
public import Patience.OrdersBimatrixClassifyTM2
public import Patience.OrdersStackActiveLinker

/-! # The physical binary bimatrix dimension and block preparation.
Produce the actual N−2 word by a charged literal-two and subtraction,
then classify both actual addresses with two preserved comparisons apiece.
No padded core dimension or auxiliary tag is supplied as input. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixFrontTM2
open Turing Patience.Orders.Binary StackLinker StackActiveLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
abbrev Place := BimatrixClassifyTM2.Place
inductive Bank | size | row | col | two | base
  | literal (b : SpanWordTransformTM2.Bank)
  | subtract (b : RecipePairConditionalTM2.Bank)
  | classify (col : Bool) (b : BimatrixClassifyTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | literal (p : SpanWordTransformTM2.Phase) | subtract (p : RecipePairConditionalTM2.Phase)
  | row (p : BimatrixClassifyTM2.Phase) | col (r : Place) (p : BimatrixClassifyTM2.Phase)
  | done (r c : Place) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .size | .out => .two | b => .literal b
def subSlot : RecipePairConditionalTM2.Bank → Bank
  | .left => .size | .right => .two | .trial => .base | b => .subtract b
def classSlot (c : Bool) : BimatrixClassifyTM2.Bank → Bank
  | .size => .base | .index => if c then .col else .row | b => .classify c b
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h;cases a <;> cases b <;> simp_all [litSlot]⟩,fun _=>Equiv.refl Bool⟩
def subLayout : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h;cases a <;> cases b <;> simp_all [subSlot]⟩,fun _=>Equiv.refl Bool⟩
def classLayout (c : Bool) : Layout BimatrixClassifyTM2.Alphabet Alphabet :=
  ⟨⟨classSlot c,by intro a b h;cases c <;> cases a <;> cases b <;> simp_all [classSlot]⟩,fun _=>Equiv.refl Bool⟩
def nextSub : Register → Phase | some true => .row (.forward (.packet (.left,false))) | _ => .invalid
def machine : Phase → Stmt
  | .literal p => relocate litLayout Phase.literal (fun _=>.subtract (.packet (.left,false))) (SpanWordTransformTM2.machine p)
  | .subtract p => relocate subLayout Phase.subtract nextSub (RecipePairConditionalTM2.machine p)
  | .row (.done r) => .goto (fun _=>.col r (.forward (.packet (.left,false))))
  | .row p => relocate (classLayout false) Phase.row (fun _=>.invalid) (BimatrixClassifyTM2.machine p)
  | .col r (.done c) => .goto (fun _=>.done r c)
  | .col r p => relocate (classLayout true) (Phase.col r) (fun _=>.invalid) (BimatrixClassifyTM2.machine p)
  | .done .. | .invalid => .halt
def owned (n i j two base : List Bool) : Stacks
  | .size => n | .row => i | .col => j | .two => two | .base => base | _ => []
def start (n i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.literal (.take (.literal 2))),v,owned n i j [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | literal p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | subtract p => rw [machine,relocate_calls];exact RecipePairConditionalTM2.stack_calls p
  | row p => cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate (classLayout false) Phase.row (fun _=>.invalid) (BimatrixClassifyTM2.machine _))≤1;rw [relocate_calls];exact BimatrixClassifyTM2.stack_calls _)
  | col r p => cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate (classLayout true) (Phase.col r) (fun _=>.invalid) (BimatrixClassifyTM2.machine _))≤1;rw [relocate_calls];exact BimatrixClassifyTM2.stack_calls _)
  | _ => exact Nat.zero_le _
private theorem view {K : Type} (e : Layout (fun _ : K=>Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]
private theorem frame_eq {K : Type} (e : Layout (fun _ : K=>Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) {s t : Stacks} {d : K→List Bool}
    (hp : project e s=d) (hv : ∀ k,d k=t (e.slot k))
    (hf : ∀ j,(∀ k,j≠e.slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e=>h ⟨k,e⟩)

theorem encoded_front {w N i j : ℕ} (hN : N<2^w) (hN2 : 2≤N) (hi : i<2^w) (hj : j<2^w) (v : Register) :
    ∃ k≤112*w+66, ∃ z s,
      Ticks (TM2.step machine) k (start (bits w N) (bits w i) (bits w j) v)
        ⟨some (.done (BimatrixClassifyTM2.classify (N-2) i) (BimatrixClassifyTM2.classify (N-2) j)),z,s⟩ ∧
      s .size=bits w N ∧ s .base=bits w (N-2) ∧ s .row=bits w i ∧ s .col=bits w j := by
  let n := bits w N
  let I := bits w i
  let J := bits w j
  let T := bits w 2
  let B := bits w (N-2)
  let a := BimatrixClassifyTM2.classify (N-2) i
  let b := BimatrixClassifyTM2.classify (N-2) j
  have h2 : 2<2^w := by omega
  have hB : N-2<2^w := by omega
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_literal 2 n v
  rw [show n.length=w from bits_length ..] at hk e
  obtain ⟨s,f,hp,hf⟩ := halt_to_next litLayout Phase.literal (fun _=>.subtract (.packet (.left,false)))
    SpanWordTransformTM2.machine machine (fun _=>rfl) e (b:=start n I J v) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _=>rfl)];cases j <;> rfl)
  have es : s=owned n I J T [] := by
    apply frame_eq litLayout (fun _=>rfl) hp
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [es] at f
  obtain ⟨l,hl,g⟩ := RecipePairConditionalTM2.encoded_conditional hN h2 z
  have hnot : ¬N<2 := by omega
  simp only [hN2,decide_true,hnot,ite_false] at g
  obtain ⟨s',f',hp',hf'⟩ := halt_to_next subLayout Phase.subtract nextSub RecipePairConditionalTM2.machine machine
    (fun _=>rfl) g (b:=⟨some (.subtract (.packet (.left,false))),z,owned n I J T []⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _=>rfl)];cases j <;> rfl)
  have es' : s'=owned n I J T B := by
    apply frame_eq subLayout (fun _=>rfl) hp'
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf' j hj];cases j <;> first | rfl | exact False.elim (hj .trial rfl)
  rw [es'] at f'
  obtain ⟨m,hm,g₁⟩ := BimatrixClassifyTM2.encoded_classify hB hi (some true)
  obtain ⟨⟨p,z₁,s₁⟩,h₁,hp₁,hf₁⟩ := relocate_active (classLayout false) Phase.row (fun _=>.invalid)
    BimatrixClassifyTM2.machine machine (by
      intro p v s u h hu
      cases p with
      | done r =>
        have h' : u.l=none := by rw [←Option.some.inj h];rfl
        exact False.elim (hu h')
      | _ => rfl) g₁ (by simp)
    (b:=⟨some (.row (.forward (.packet (.left,false)))),some true,owned n I J T B⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _=>rfl)];cases j <;> first | rfl | (rename_i k;cases k <;> rfl))
  obtain ⟨hp₁a,hz₁,hp₁s⟩ := hp₁
  change p=some (.row (.done a)) at hp₁a
  subst p
  have hN₁ : s₁ .size=n := hf₁ _ (by intro j;cases j <;> simp [classLayout,classSlot])
  have hJ₁ : s₁ .col=J := hf₁ _ (by intro j;cases j <;> simp [classLayout,classSlot])
  have hB₁ := congrFun hp₁s BimatrixClassifyTM2.Bank.size
  rw [view _ (fun _=>rfl)] at hB₁
  have hI₁ := congrFun hp₁s BimatrixClassifyTM2.Bank.index
  rw [view _ (fun _=>rfl)] at hI₁
  have hnext : TM2.step machine ⟨some (.row (.done a)),z₁,s₁⟩ =
      some ⟨some (.col a (.forward (.packet (.left,false)))),z₁,s₁⟩ := rfl
  obtain ⟨p,hp,g₂⟩ := BimatrixClassifyTM2.encoded_classify hB hj z₁
  obtain ⟨⟨q,z₂,s₂⟩,h₂,hp₂,hf₂⟩ := relocate_active (classLayout true) (Phase.col a) (fun _=>.invalid)
    BimatrixClassifyTM2.machine machine (by
      intro p v s u h hu
      cases p with
      | done r =>
        have h' : u.l=none := by rw [←Option.some.inj h];rfl
        exact False.elim (hu h')
      | _ => rfl) g₂ (by simp)
    (b:=⟨some (.col a (.forward (.packet (.left,false)))),z₁,s₁⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext j;rw [view _ (fun _=>rfl)]
      cases j with
      | size => exact hB₁
      | index => exact hJ₁
      | trial c => cases c <;> exact hf₁ (.classify true (.trial _)) (by intro j;cases j <;> simp [classLayout,classSlot])
      | scratch c => exact hf₁ (.classify true (.scratch c)) (by intro j;cases j <;> simp [classLayout,classSlot]))
  obtain ⟨hq,hz₂,hp₂s⟩ := hp₂
  change q=some (.col a (.done b)) at hq
  subst q
  have hN₂ : s₂ .size=n := (hf₂ _ (by intro j;cases j <;> simp [classLayout,classSlot])).trans hN₁
  have hI₂ : s₂ .row=I := (hf₂ _ (by intro j;cases j <;> simp [classLayout,classSlot])).trans hI₁
  have hB₂ := congrFun hp₂s BimatrixClassifyTM2.Bank.size
  rw [view _ (fun _=>rfl)] at hB₂
  have hJ₂ := congrFun hp₂s BimatrixClassifyTM2.Bank.index
  rw [view _ (fun _=>rfl)] at hJ₂
  refine ⟨k+l+m+1+p+1,by omega,z₂,s₂,?_,hN₂,hB₂,hI₂,hJ₂⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join f f') h₁) (ticks_one hnext)) h₂) (ticks_one rfl)

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
end Patience.Orders.Query.BimatrixFrontTM2
