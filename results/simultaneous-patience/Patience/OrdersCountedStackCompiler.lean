module
public import Patience.OrdersCountedTapeShuttle

/-! # Quantitative refinement by the standard Mathlib TM2 → TM1 compiler
Counts the literal tape compiler's execution for every actual stack
statement. A finite per-label instruction bound and actual initial maximum
stack length give an explicit bound for any already certified TM2 execution.
No arbitrary Lean step has been classified as a valid stack instruction. -/
@[expose] public section
namespace Patience.Orders.Binary.CountedStackCompiler

open Function Turing Turing.TM2to1 CountedTapeShuttle
open ConditionalTM2 (Ticks ticks_join ticks_one)

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

def stackCalls : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ p | .peek _ _ p | .pop _ _ p => stackCalls p+1
  | .load _ p => stackCalls p
  | .branch _ p q => max (stackCalls p) (stackCalls q)
  | .goto _ | .halt => 0

omit [DecidableEq K] in
theorem stack_calls_stRun {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) :
    stackCalls (stRun o q)=stackCalls q+1 := by
  cases o <;> rfl

def Bounded (s : ∀ k, List (Γ k)) (n : ℕ) : Prop :=
  ∀ k, (s k).length≤n

theorem update_bound (s : ∀ k, List (Γ k)) (n : ℕ) (hs : Bounded s n)
    (k : K) (v : σ) (o : StAct K Γ σ k) :
    Bounded (update s k (stWrite v (s k) o)) (n+1) := by
  intro j
  by_cases h : j=k
  · subst j
    rw [Function.update_self]
    exact (stack_write_length v (s k) o).trans (by have := hs k;omega)
  · rw [Function.update_of_ne h]
    exact (hs j).trans (Nat.le_succ _)

omit [DecidableEq K] in
theorem bound_mono {s : ∀ k, List (Γ k)} {n m : ℕ} (h : Bounded s n) (e : n≤m) :
    Bounded s m := fun k => (h k).trans e

theorem statement_size {s : ∀ k, List (Γ k)} (q : TM2.Stmt Γ Λ σ) (v : σ) (n : ℕ)
    (hs : Bounded s n) : Bounded (TM2.stepAux q v s).stk (n+stackCalls q) := by
  induction q using stmtStRec generalizing v s n with
  | run k o q ih =>
    rw [step_run,stack_calls_stRun]
    have h := update_bound s n hs k v o
    exact bound_mono (ih _ _ h) (by omega)
  | load f q ih => exact ih (f v) n hs
  | branch f p q ip iq =>
    cases h : f v
    · simp only [TM2.stepAux,h,cond]
      exact bound_mono (iq v n hs) (by
        simp only [stackCalls]
        exact Nat.add_le_add_left (le_max_right ..) _)
    · simp only [TM2.stepAux,h,cond]
      exact bound_mono (ip v n hs) (by
        simp only [stackCalls]
        exact Nat.add_le_add_left (le_max_left ..) _)
  | goto => exact hs
  | halt => exact hs

set_option maxHeartbeats 450000 in
theorem translate_statement (M : Program Γ Λ σ) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (L : ListBlank (∀ k, Option (Γ k)))
    (hL : ∀ k, L.map (proj k)=ListBlank.mk ((S k).map some).reverse)
    (n b : ℕ) (hs : Bounded S n) (hb : n+stackCalls q≤b) :
    ∃ out : TapeCfg Γ Λ σ, ∃ t≤stackCalls q*(2*b+3),
      TrCfg (TM2.stepAux q v S) out ∧
      Ticks (TM1.step (tr M)) t (TM1.stepAux (trNormal q) v (tape L)) out := by
  induction q using stmtStRec generalizing v S L n with
  | run k o q ih =>
    let v' := stVar v (S k) o
    let S' := update S k (stWrite v (S k) o)
    obtain ⟨L',hL',h⟩ := one_stack_action M o q hL
    have H : Bounded S' (n+1) := update_bound S n hs k v o
    have hb' : n+1+stackCalls q≤b := by rw [stack_calls_stRun] at hb;omega
    obtain ⟨t,nt,hnt,hh,ht⟩ := ih v' S' L' hL' (n+1) H hb'
    have n0 := hs k
    have n1 := H k
    have H0 : (S k).length+1+(S' k).length+1≤2*b+3 := by omega
    have htime : ((S k).length+1+(S' k).length+1)+nt≤stackCalls (stRun o q)*(2*b+3) := by
      rw [stack_calls_stRun,Nat.add_mul,Nat.one_mul]
      omega
    exact ⟨t,_,htime,by rw [step_run]; exact hh,ticks_join h ht⟩
  | load f q ih => exact ih (f v) S L hL n hs hb
  | branch f p q ip iq =>
    cases e : f v
    · have hb' : n+stackCalls q≤b :=
        (Nat.add_le_add_left (le_max_right ..) n).trans hb
      obtain ⟨z,t,ht,hz,hs'⟩ := iq v S L hL n hs hb'
      refine ⟨z,t,ht.trans (Nat.mul_le_mul_right _ (le_max_right ..)),?_,?_⟩
      · simpa only [TM2.stepAux,e,cond] using hz
      · simpa only [trNormal,TM1.stepAux,e,cond] using hs'
    · have hb' : n+stackCalls p≤b :=
        (Nat.add_le_add_left (le_max_left ..) n).trans hb
      obtain ⟨z,t,ht,hz,hs'⟩ := ip v S L hL n hs hb'
      refine ⟨z,t,ht.trans (Nat.mul_le_mul_right _ (le_max_left ..)),?_,?_⟩
      · simpa only [TM2.stepAux,e,cond] using hz
      · simpa only [trNormal,TM1.stepAux,e,cond] using hs'
  | goto f => exact ⟨_,0,by simp [stackCalls],.mk L hL,.nil _⟩
  | halt => exact ⟨_,0,by simp [stackCalls],.mk L hL,.nil _⟩

theorem translate_step (M : Program Γ Λ σ)
    {c d : TM2.Cfg Γ Λ σ} {x : TapeCfg Γ Λ σ} (hc : TrCfg c x)
    (h : TM2.step M c=some d) (n b B : ℕ) (hs : Bounded c.stk n)
    (hB : ∀ q, stackCalls (M q)≤B) (hb : n+B≤b) :
    ∃ y : TapeCfg Γ Λ σ, ∃ t≤1+B*(2*b+3), TrCfg d y ∧
      Ticks (TM1.step (tr M)) t x y ∧ Bounded d.stk (n+B) := by
  cases hc with
  | @mk q v S L hL =>
    cases q with
    | none => simp [TM2.step] at h
    | some q =>
      simp only [TM2.step,Option.some.injEq] at h
      subst d
      have hb' : n+stackCalls (M q)≤b := (Nat.add_le_add_left (hB q) n).trans hb
      obtain ⟨y,t,ht,hy,he⟩ := translate_statement M (M q) v S L hL n b hs hb'
      have E : TM1.step (tr M) ⟨some (.normal q),v,tape L⟩=
          some (TM1.stepAux (trNormal (M q)) v (tape L)) := rfl
      refine ⟨y,t+1,?_,hy,.cons E he,?_⟩
      · have hs' := ht.trans (Nat.mul_le_mul_right (2*b+3) (hB q))
        omega
      · exact bound_mono (statement_size (M q) v n hs) (Nat.add_le_add_left (hB q) n)

theorem translate_run_with_capacity (M : Program Γ Λ σ)
    {c d : TM2.Cfg Γ Λ σ} {t : ℕ} (h : Ticks (TM2.step M) t c d)
    {x : TapeCfg Γ Λ σ} (hc : TrCfg c x) (n b B : ℕ) (hs : Bounded c.stk n)
    (hB : ∀ q, stackCalls (M q)≤B) (hb : n+t*B≤b) :
    ∃ y : TapeCfg Γ Λ σ, ∃ t'≤t*(1+B*(2*b+3)),
      TrCfg d y ∧ Ticks (TM1.step (tr M)) t' x y := by
  induction h generalizing x n with
  | nil c => exact ⟨x,0,by simp,hc,.nil _⟩
  | @cons t c d e hd th ih =>
    have hsum : n+B≤b := by rw [Nat.succ_mul] at hb;omega
    obtain ⟨y,a,ha,hy,hp,hs'⟩ := translate_step M hc hd n b B hs hB hsum
    have hb' : n+B+t*B≤b := by rw [Nat.succ_mul] at hb;omega
    obtain ⟨z,c,hc,hr,hq⟩ := ih hy (n+B) hs' hb'
    have hh : a+c≤(t+1)*(1+B*(2*b+3)) := by rw [Nat.succ_mul];omega
    exact ⟨z,a+c,hh,hr,ticks_join hp hq⟩

theorem translate_run (M : Program Γ Λ σ) {c d : TM2.Cfg Γ Λ σ} {t : ℕ}
    (h : Ticks (TM2.step M) t c d)
    {x : TapeCfg Γ Λ σ} (hc : TrCfg c x) (n B : ℕ) (hs : Bounded c.stk n)
    (hB : ∀ q, stackCalls (M q)≤B) :
    ∃ y : TapeCfg Γ Λ σ, ∃ t'≤t*(1+B*(2*(n+t*B)+3)),
      TrCfg d y ∧ Ticks (TM1.step (tr M)) t' x y :=
  translate_run_with_capacity M h hc n (n+t*B) B hs hB le_rfl

end Patience.Orders.Binary.CountedStackCompiler
