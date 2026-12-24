module
public import Patience.OrdersRecipeTourMainReadMachine
public import Patience.OrdersRecipeTourSuccessorTM2

/-! # Actual main-read comparison and the three paid group copies.
Group equality is terminal; otherwise the exact physical successor operands
and both later column group owners are available. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourMainPrepTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Register := Option Bool
inductive Bank | order | rowU | rowV | groupG | groupH | g2 | g3 | h2
  | eq (b : RecipeTourEqualityTM2.Bank) | copy (n : Fin 3) (b : SpanWordTransformTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | eq (p : RecipeTourEqualityTM2.Phase)
  | copy (n : Fin 3) (p : SpanWordTransformTM2.Phase) | ready | equal | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def eqSlot : RecipeTourEqualityTM2.Bank → Bank
  | .left => .groupG | .right => .groupH | b => .eq b
def source (n : Fin 3) : Bank := if n=0 then .groupG else if n=1 then .g2 else .groupH
def target (n : Fin 3) : Bank := if n=0 then .g2 else if n=1 then .g3 else .h2
def copySlot (n : Fin 3) : SpanWordTransformTM2.Bank → Bank
  | .src => source n | .out => target n | b => .copy n b
def eqLayout : Layout RecipeTourEqualityTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot,by intro a b h;cases a <;> cases b <;> simp_all [eqSlot]⟩,fun _ => Equiv.refl Bool⟩
def copyLayout (n : Fin 3) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨copySlot n,by intro a b h;fin_cases n <;> cases a <;> cases b <;> simp_all [copySlot,source,target]⟩,fun _ => Equiv.refl Bool⟩
def nextEq : Register → Phase
  | some true => .equal | some false => .copy 0 (.take (.mask true)) | none => .invalid
def nextCopy (n : Fin 3) : Phase := if n=0 then .copy 1 (.take (.mask true))
  else if n=1 then .copy 2 (.take (.mask true)) else .ready
def machine : Phase → Stmt
  | .eq p => relocate eqLayout Phase.eq nextEq (RecipeTourEqualityTM2.machine p)
  | .copy n p => relocate (copyLayout n) (Phase.copy n) (fun _ => nextCopy n) (SpanWordTransformTM2.machine p)
  | .ready | .equal | .invalid => .halt

def owned (r u v g h a b g2 g3 h2 : List Bool) : Stacks
  | .order => r | .rowU => u | .rowV => v | .groupG => g | .groupH => h
  | .eq .firstTrial => a | .eq .secondTrial => b | .g2 => g2 | .g3 => g3 | .h2 => h2
  | _ => []
def start (r u g v h : List Bool) (z : Register) : Cfg :=
  ⟨some (.eq (.forward (.packet (.left,false)))),z,owned r u v g h [] [] [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | eq p => rw [machine,relocate_calls];exact RecipeTourEqualityTM2.stack_calls p
  | copy n p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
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

private theorem copy_run (n : Fin 3) (s : Stacks) (w : ℕ) (hw : (s (source n)).length=w)
    (he : s (target n)=[]) (hs : ∀ b,s (.copy n b)=[]) (v : Register) :
    ∃ k≤7*w+4, ∃ z,
      Ticks (TM2.step machine) k ⟨some (.copy n (.take (.mask true))),v,s⟩
        ⟨some (nextCopy n),z,Function.update s (target n) (s (source n))⟩ := by
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_transform (.mask true) (s (source n)) v
  rw [SpanWordTransformMachine.word_mask_true] at e
  obtain ⟨t,f,hp,hf⟩ := halt_to_next (copyLayout n) (Phase.copy n) (fun _ => nextCopy n)
    SpanWordTransformTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.copy n (.take (.mask true))),v,s⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> first | rfl | exact he | exact hs _)
  have et : t=Function.update s (target n) (s (source n)) := by
    apply framing (copyLayout n) (fun _ => rfl) hp
    · intro j;fin_cases n <;> cases j <;> simp [copyLayout,copySlot,source,target,Function.update,SpanWordTransformTM2.bank] <;> exact hs _
    · intro j hj;rw [hf j hj]
      have hne : j≠target n := hj .out
      simp [Function.update,hne]
  rw [et] at f
  simp [hw,SpanWordTransformMachine.price] at hk
  exact ⟨k,hk,z,f⟩

theorem encoded_prep {w g h : ℕ} (hg : g<2^w) (hh : h<2^w)
    (r u v : List Bool) (z : Register) :
    let G := bits w g
    let H := bits w h
    let A := bits w (conditional w g h).1.1
    let B := bits w (conditional w h g).1.1
    let b := (eqRun w g h).1
    ∃ k≤63*w+37, ∃ z',
      Ticks (TM2.step machine) k (start r u G v H z)
        ⟨some (if b then .equal else .ready),z',owned r u v G H A B
          (if b then [] else G) (if b then [] else G) (if b then [] else H)⟩ := by
  intro G H A B b
  obtain ⟨k,hk,e⟩ := RecipeTourEqualityTM2.encoded_equality hg hh z
  obtain ⟨s,f,hp,hf⟩ := halt_to_next eqLayout Phase.eq nextEq RecipeTourEqualityTM2.machine machine
    (fun _ => rfl) e (b := start r u G v H z) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> rfl)
  have es : s=owned r u v G H A B [] [] [] := by
    apply framing eqLayout (fun _ => rfl) hp
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | (rename_i j;cases j <;> first | rfl | exact False.elim (hj .firstTrial rfl) | exact False.elim (hj .secondTrial rfl))
  rw [es] at f
  by_cases hb : b
  · change Ticks (TM2.step machine) k _ ⟨some (nextEq (some b)),some b,owned r u v G H A B [] [] []⟩ at f
    simpa [hb,nextEq] using (show ∃ k≤63*w+37, ∃ z', Ticks (TM2.step machine) k (start r u G v H z)
      ⟨some .equal,z',owned r u v G H A B [] [] []⟩ from ⟨k,by omega,some b,by simpa [hb,nextEq] using f⟩)
  · change Ticks (TM2.step machine) k _ ⟨some (nextEq (some b)),some b,owned r u v G H A B [] [] []⟩ at f
    have hb' : b=false := Bool.eq_false_iff.mpr hb
    rw [hb'] at f
    obtain ⟨l,hl,z₁,g₁⟩ := copy_run 0 (owned r u v G H A B [] [] []) w (by simp [source,owned,G,bits_length]) rfl (by intro j;rfl) (some false)
    have e₁ : Function.update (owned r u v G H A B [] [] []) (target 0) (owned r u v G H A B [] [] [] (source 0)) =
        owned r u v G H A B G [] [] := by funext j;cases j <;> (try cases_type RecipeTourEqualityTM2.Bank) <;> simp [target,source,Function.update,owned]
    rw [e₁] at g₁
    obtain ⟨m,hm,z₂,g₂⟩ := copy_run 1 (owned r u v G H A B G [] []) w (by simp [source,owned,G,bits_length]) rfl (by intro j;rfl) z₁
    have e₂ : Function.update (owned r u v G H A B G [] []) (target 1) (owned r u v G H A B G [] [] (source 1)) =
        owned r u v G H A B G G [] := by funext j;cases j <;> (try cases_type RecipeTourEqualityTM2.Bank) <;> simp [target,source,Function.update,owned]
    rw [e₂] at g₂
    obtain ⟨n,hn,z₃,g₃⟩ := copy_run 2 (owned r u v G H A B G G []) w (by simp [source,owned,H,bits_length]) rfl (by intro j;rfl) z₂
    have e₃ : Function.update (owned r u v G H A B G G []) (target 2) (owned r u v G H A B G G [] (source 2)) =
        owned r u v G H A B G G H := by funext j;cases j <;> (try cases_type RecipeTourEqualityTM2.Bank) <;> simp [target,source,Function.update,owned]
    rw [e₃] at g₃
    rw [hb']
    exact ⟨k+l+m+n,by omega,z₃,ticks_join (ticks_join (ticks_join f g₁) g₂) g₃⟩

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
end Patience.Orders.Query.RecipeTourMainPrepTM2
