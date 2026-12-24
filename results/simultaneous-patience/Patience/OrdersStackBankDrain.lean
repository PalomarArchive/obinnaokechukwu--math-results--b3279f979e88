module
public import Patience.OrdersStackLinker

/-! # Counted one-bank drain for an actual standard stack program
A drain reads and discards one real symbol per transition, including an
empty test, preserving every other stack by the standard TM2 semantics. -/
@[expose] public section
namespace Patience.Orders.Binary.StackBankDrain
open Turing Function StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

variable {K : Type} {Γ : K → Type} {Λ : Type} [DecidableEq K]

def loop (j : K) (again next : Λ) : TM2.Stmt Γ Λ (Option Bool) :=
  .pop j (fun _ x => x.map (fun _ => false)) (.goto (fun | none => next | some _ => again))

omit [DecidableEq K] in
theorem stack_calls (j : K) (p q : Λ) : stackCalls (loop (Γ := Γ) j p q)=1 := rfl

theorem step_empty (M : Λ → TM2.Stmt Γ Λ (Option Bool)) (k : K) (p q : Λ)
    (hM : M p=loop k p q) (s : ∀ j,List (Γ j)) (v : Option Bool) (h : s k=[]) :
    TM2.step M ⟨some p,v,s⟩=some ⟨some q,none,s⟩ := by
  simp only [TM2.step,hM,loop,TM2.stepAux,h,List.head?_nil,List.tail_nil,Option.map_none]
  have hu : update s k ([] : List (Γ k))=s := by
    rw [←h]
    exact Function.update_eq_self _ _
  rw [hu]

theorem step_nonempty (M : Λ → TM2.Stmt Γ Λ (Option Bool)) (k : K) (p q : Λ)
    (hM : M p=loop k p q) (s : ∀ j,List (Γ j)) (v : Option Bool)
    (x : Γ k) (xs : List (Γ k)) (h : s k=x::xs) :
    TM2.step M ⟨some p,v,s⟩=some ⟨some p,some false,update s k xs⟩ := by
  simp only [TM2.step,hM,loop,TM2.stepAux,h,List.head?_cons,List.tail_cons,Option.map_some]

theorem drain (M : Λ → TM2.Stmt Γ Λ (Option Bool)) (k : K) (p q : Λ)
    (hM : M p=loop k p q) (s : ∀ j,List (Γ j)) (v : Option Bool) :
    Ticks (TM2.step M) ((s k).length+1) ⟨some p,v,s⟩
      ⟨some q,none,update s k []⟩ := by
  generalize h : s k = xs
  induction xs generalizing s v with
  | nil =>
    have hU : update s k ([] : List (Γ k))=s := by rw [←h]; exact Function.update_eq_self _ _
    rw [hU]
    exact ticks_one (step_empty M k p q hM s v h)
  | cons x xs ih =>
    have hT := ih (update s k xs) (some false) (Function.update_self _ _ _)
    rw [Function.update_idem] at hT
    exact .cons (step_nonempty M k p q hM s v x xs h) hT

theorem full_frame (M : Λ → TM2.Stmt Γ Λ (Option Bool)) (k : K) (p q : Λ)
    (hM : M p=loop k p q) {s f : ∀ j,List (Γ j)} (v : Option Bool)
    (h₀ : f k=[]) (hf : ∀ j, j≠k → f j=s j) :
    Ticks (TM2.step M) ((s k).length+1) ⟨some p,v,s⟩ ⟨some q,none,f⟩ := by
  have h : update s k []=f := by
    funext j
    by_cases eq : j=k
    · subst j; rw [Function.update_self,h₀]
    · rw [Function.update_of_ne eq,hf _ eq]
  rw [←h]
  exact drain M k p q hM s v

end Patience.Orders.Binary.StackBankDrain
