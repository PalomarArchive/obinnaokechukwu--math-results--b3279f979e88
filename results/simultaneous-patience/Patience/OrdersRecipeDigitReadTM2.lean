module
public import Patience.OrdersRecipeFactorRecordWriterTM2

/-! # Read one finite digit with the existing Boolean option register
A fixed thirteen-way bounded comparison uses real top-stack peeks,
then a matching branch pops exactly one digit. Empty detection never
touches other banks; the register is reset to none in both cases. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeDigitReadTM2
open Turing Function Patience.Orders.Binary
open CountedStackCompiler (stackCalls)

abbrev Register := ConditionalTM2.Register

variable {K Λ : Type} [DecidableEq K] {Γ : K → Type}

/-- Each list entry is one fixed candidate in finite program text;
the list never comes from runtime memory. -/
def probe (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ) :
    List (Fin 13) → TM2.Stmt Γ Λ Register
  | [] => .load (fun _ => none) (.goto (fun _ => empty))
  | d::ds => .peek k (fun _ x => some (decide (x.map e=some d)))
      (.branch (fun r => r.getD false)
        (.pop k (fun _ _ => none) (.goto (fun _ => found d)))
        (probe k e found empty ds))

def read (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ) :
    TM2.Stmt Γ Λ Register := probe k e found empty (List.finRange 13)

omit [DecidableEq K] in
theorem probe_calls (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ)
    (ds : List (Fin 13)) : stackCalls (probe k e found empty ds)≤ds.length+1 := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    simp only [probe,stackCalls,List.length_cons]
    omega

omit [DecidableEq K] in
theorem read_calls (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ) :
    stackCalls (read k e found empty)≤14 := by
  simpa only [read,List.length_finRange] using probe_calls k e found empty (List.finRange 13)

theorem probe_empty (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ)
    (ds : List (Fin 13)) (v : Register) (s : ∀ k, List (Γ k)) (h : s k=[]) :
    TM2.stepAux (probe k e found empty ds) v s=⟨some empty,none,s⟩ := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih => simp only [probe,TM2.stepAux,h,List.head?_nil,Option.map_none,
      reduceCtorEq,decide_false,Option.getD_some,Bool.cond_false]; exact ih _

theorem probe_found (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ)
    (ds : List (Fin 13)) (v : Register) (s : ∀ k, List (Γ k)) (x : Γ k) (xs : List (Γ k))
    (h : s k=x::xs) (hm : e x∈ds) :
    TM2.stepAux (probe k e found empty ds) v s=
      ⟨some (found (e x)),none,update s k xs⟩ := by
  induction ds generalizing v with
  | nil => simp at hm
  | cons d ds ih =>
    by_cases hEq : e x=d
    · simp only [probe,TM2.stepAux,h,List.head?_cons,Option.map_some,hEq,
        decide_true,Option.getD_some,Bool.cond_true,List.tail_cons]
    · have hMem : e x∈ds := by
        simpa only [List.mem_cons,hEq,false_or] using hm
      simp only [probe,TM2.stepAux,h,List.head?_cons,Option.map_some,Option.some.injEq,hEq,
        decide_false,Option.getD_some,Bool.cond_false]
      exact ih _ hMem

theorem read_empty (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ)
    (v : Register) (s : ∀ k, List (Γ k)) (h : s k=[]) :
    TM2.stepAux (read k e found empty) v s=⟨some empty,none,s⟩ :=
  probe_empty k e found empty _ v s h

theorem read_found (k : K) (e : Γ k ≃ Fin 13) (found : Fin 13 → Λ) (empty : Λ)
    (v : Register) (s : ∀ k, List (Γ k)) (x : Γ k) (xs : List (Γ k)) (h : s k=x::xs) :
    TM2.stepAux (read k e found empty) v s=⟨some (found (e x)),none,update s k xs⟩ :=
  probe_found k e found empty _ v s x xs h (List.mem_finRange _)

end Patience.Orders.Query.RecipeDigitReadTM2
