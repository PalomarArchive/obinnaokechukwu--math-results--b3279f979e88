module
public import Patience.OrdersStackBankDrain

/-! # Bounded indexed sequence of physical bank drains

Each bank is popped with the actual standard TM2 instructions.
A bank excluded from the schedule is preserved. A bank in the
schedule is empty at exit. The guard is finite control over known
bank keys, not a stack-level operation on a list of banks. -/
@[expose] public section
namespace Patience.Orders.Binary.StackIndexedDrain
open Turing Function
open ConditionalTM2 (Ticks ticks_join)

variable {K Λ : Type} {Γ : K → Type} [DecidableEq K]

theorem scan (M : Λ → TM2.Stmt Γ Λ (Option Bool))
    (key : ℕ → K) (pc : ℕ → Λ) (lo n w : ℕ)
    (code : ∀ i, lo ≤ i → i < lo + n → M (pc i)=StackBankDrain.loop (key i) (pc i) (pc (i+1)))
    (s : ∀ k,List (Γ k)) (v : Option Bool)
    (lim : ∀ i, lo ≤ i → i < lo + n → (s (key i)).length ≤ w) :
    ∃ k ≤ n * (w + 1), ∃ (r : Option Bool) (f : ∀ k,List (Γ k)),
      Ticks (TM2.step M) k ⟨some (pc lo),v,s⟩ ⟨some (pc (lo+n)),r,f⟩ ∧
      (∀ j, (∃ i, lo ≤ i ∧ i < lo + n ∧ key i = j) → f j=[]) ∧
      (∀ j, (∀ i, lo ≤ i → i < lo + n → key i ≠ j) → f j=s j) := by
  induction n generalizing lo s v with
  | zero =>
    exact ⟨0,by simp, v,s, .nil _, fun _ ⟨_,h,t,_⟩ => False.elim (by omega),fun _ _ => rfl⟩
  | succ n ih =>
    let d := update s (key lo) []
    have one := StackBankDrain.drain M (key lo) (pc lo) (pc (lo+1)) (code lo (by omega) (by omega)) s v
    have remLimit (i : ℕ) (hl : lo + 1 ≤ i) (hr : i < lo + 1 + n) : (d (key i)).length ≤ w := by
      by_cases h : key i=key lo
      · rw [h]; unfold d; rw [update_self]; exact Nat.zero_le _
      · rw [show d (key i)=s (key i) from update_of_ne h _ _]
        exact lim i (by omega) (by omega)
    obtain ⟨k,hk,r,f,steps,empt,rest⟩ := ih (lo+1)
      (fun i hl hr => by exact code i (by omega) (by omega)) d none remLimit
    rw [show lo+1+n=lo+(n+1) by omega] at steps
    have hb : (s (key lo)).length ≤ w := lim lo (by omega) (by omega)
    refine ⟨_,?_,r,f,ticks_join one steps,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro j ⟨i,hl,hr,ei⟩
      by_cases h : lo + 1 ≤ i
      · exact empt j ⟨i,h,by omega,ei⟩
      · have eq : i=lo := by omega
        subst i
        by_cases further : ∃ i, lo + 1 ≤ i ∧ i < lo + 1 + n ∧ key i = j
        · exact empt j further
        · have er := rest j (fun i a b c => further ⟨i,a,b,c⟩)
          rw [←ei] at er ⊢
          exact er.trans (update_self _ _ _)
    · intro j h
      have er := rest j (fun i a b => h i (by omega) (by omega))
      exact er.trans (update_of_ne (fun e => h lo (by omega) (by omega) e.symm) _ _)

end Patience.Orders.Binary.StackIndexedDrain
