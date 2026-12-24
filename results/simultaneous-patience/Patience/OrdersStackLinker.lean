module
public import Patience.OrdersCountedStackCompiler

/-! # Bank-preserving relocations of literal finite-stack instructions
Link a stage's finite bank names into one physical stack array. Relocation
does not move or duplicate any symbols. A stage cannot access banks
outside its embedding; all original instruction charges are preserved.
A caller may reuse a physical bank by changing the *static* embedding
at a fixed control transition, only after proving the next stage view. -/
@[expose] public section
namespace Patience.Orders.Binary.StackLinker
open Turing Function CountedStackCompiler

variable {K J Λ Δ σ : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

structure Layout (Γ : K → Type) (Ω : J → Type) where
  slot : K ↪ J
  symbols : ∀ k, Γ k ≃ Ω (slot k)

def project (e : Layout Γ Ω) (s : ∀ j, List (Ω j)) (k : K) : List (Γ k) :=
  (s (e.slot k)).map (e.symbols k).symm

def relocate (e : Layout Γ Ω) (next : Λ → Δ) (finish : σ → Δ) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Ω Δ σ
  | .push k f q => .push (e.slot k) (fun v => e.symbols k (f v)) (relocate e next finish q)
  | .peek k f q => .peek (e.slot k) (fun v x => f v (x.map (e.symbols k).symm)) (relocate e next finish q)
  | .pop k f q => .pop (e.slot k) (fun v x => f v (x.map (e.symbols k).symm)) (relocate e next finish q)
  | .load f q => .load f (relocate e next finish q)
  | .branch f p q => .branch f (relocate e next finish p) (relocate e next finish q)
  | .goto f => .goto (next ∘ f)
  | .halt => .goto finish

omit [DecidableEq K] [DecidableEq J] in
theorem relocate_calls (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (q : TM2.Stmt Γ Λ σ) : stackCalls (relocate e tag finish q)=stackCalls q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    simp only [relocate,stackCalls,ih]
  | branch _ _ _ ih ih' => simp only [relocate,stackCalls,ih,ih']
  | goto _ | halt => rfl

theorem project_push (e : Layout Γ Ω) (s : ∀ j, List (Ω j)) (k : K) (x : Γ k) :
    project e (update s (e.slot k) (e.symbols k x::s (e.slot k)))=
       update (project e s) k (x::project e s k) := by
  funext j
  by_cases h : j=k
  · subst j
    simp only [project,update_self,List.map_cons,Equiv.symm_apply_apply]
  · rw [Function.update_of_ne h]
    have hh : e.slot j≠e.slot k := fun eq => h (e.slot.injective eq)
    simp only [project,Function.update_of_ne hh]

theorem project_pop (e : Layout Γ Ω) (s : ∀ j, List (Ω j)) (k : K) :
    project e (update s (e.slot k) (s (e.slot k)).tail)=
       update (project e s) k (project e s k).tail := by
  funext j
  by_cases h : j=k
  · subst j
    simp only [project,update_self]
    cases s (e.slot k) <;> rfl
  · rw [Function.update_of_ne h]
    have hh : e.slot j≠e.slot k := fun eq => h (e.slot.injective eq)
    simp only [project,Function.update_of_ne hh]

omit [DecidableEq K] [DecidableEq J] in
theorem project_head (e : Layout Γ Ω) (s : ∀ j, List (Ω j)) (k : K) :
    (project e s k).head?=((s (e.slot k)).head?).map (e.symbols k).symm := by
  simp only [project,List.head?_map]

def Label (tag : Λ → Δ) (finish : σ → Δ) (c : TM2.Cfg Γ Λ σ) : Δ :=
  match c.l with
  | some p => tag p
  | none => finish c.var

theorem relocate_step (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (q : TM2.Stmt Γ Λ σ) (s : ∀ j, List (Ω j)) (v : σ) :
    let x := TM2.stepAux q v (project e s)
    let y := TM2.stepAux (relocate e tag finish q) v s
    y.l=some (Label tag finish x) ∧ y.var=x.var ∧ project e y.stk=x.stk := by
  induction q generalizing s v with
  | push k f q ih =>
    simp only [relocate,TM2.stepAux,←project_push]
    exact ih _ _
  | peek k f q ih =>
    simp only [relocate,TM2.stepAux,project_head]
    exact ih _ _
  | pop k f q ih =>
    simp only [relocate,TM2.stepAux,project_head,←project_pop]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ih ih' =>
    cases h : f v
    · simp only [relocate,TM2.stepAux,h,cond]
      exact ih' _ _
    · simp only [relocate,TM2.stepAux,h,cond]
      exact ih _ _
  | goto f => exact ⟨rfl,rfl,rfl⟩
  | halt => exact ⟨rfl,rfl,rfl⟩

omit [DecidableEq K] in
theorem relocate_frame (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (q : TM2.Stmt Γ Λ σ) (s : ∀ j, List (Ω j)) (v : σ)
    (j : J) (hj : ∀ k, j≠e.slot k) :
    (TM2.stepAux (relocate e tag finish q) v s).stk j=s j := by
  induction q generalizing s v with
  | push k f q ih =>
    simp only [relocate,TM2.stepAux]
    exact (ih _ _).trans (update_of_ne (hj k) ..)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [relocate,TM2.stepAux]
    exact (ih _ _).trans (update_of_ne (hj k) ..)
  | load f q ih => exact ih _ _
  | branch f p q ih ih' =>
    cases h : f v
    · simp only [relocate,TM2.stepAux,h,cond]
      exact ih' _ _
    · simp only [relocate,TM2.stepAux,h,cond]
      exact ih _ _
  | goto f | halt => rfl

theorem relocate_source_step (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (hcode : ∀ q, parent (tag q)=relocate e tag finish (child q))
    (q : Λ) (s : ∀ j, List (Ω j)) (v : σ) (x : TM2.Cfg Γ Λ σ)
    (h : TM2.step child ⟨some q,v,project e s⟩=some x) :
    ∃ z : TM2.Cfg Ω Δ σ, TM2.step parent ⟨some (tag q),v,s⟩=some z ∧
      z.l=some (Label tag finish x) ∧ z.var=x.var ∧ project e z.stk=x.stk ∧
      (∀ j, (∀ k, j≠e.slot k) → z.stk j=s j) := by
  have hx : TM2.stepAux (child q) v (project e s)=x := Option.some.inj h
  refine ⟨TM2.stepAux (relocate e tag finish (child q)) v s,?_,?_⟩
  · rw [TM2.step,hcode]
  · have hh := relocate_step e tag finish (child q) s v
    rw [hx] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2,fun j => relocate_frame e tag finish (child q) s v j⟩

open ConditionalTM2 (Ticks)

def Related (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (a : TM2.Cfg Γ Λ σ) (b : TM2.Cfg Ω Δ σ) : Prop :=
  b.l=some (Label tag finish a) ∧ b.var=a.var ∧ project e b.stk=a.stk

theorem relocate_run (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (hcode : ∀ q, parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ}
    (h : Ticks (TM2.step child) n a z)
    {b : TM2.Cfg Ω Δ σ} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step parent) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k, j≠e.slot k) → d.stk j=b.stk j) := by
  induction h generalizing b with
  | nil _ => exact ⟨b,.nil b,hb,fun _ _ => rfl⟩
  | @cons n a u z h hu ih =>
    rcases a with ⟨p,v,r⟩
    cases p with
    | none => cases h
    | some q =>
      rcases b with ⟨p',v',s⟩
      obtain ⟨hq,hv,hs⟩ := hb
      change p'=some (tag q) at hq
      change v'=v at hv
      change project e s=r at hs
      subst p'
      subst v'
      subst r
      obtain ⟨mid,hM,hl,hv,hs,hf⟩ := relocate_source_step e tag finish child parent hcode q s v u h
      obtain ⟨d,hD,hr,hf'⟩ := ih ⟨hl,hv,hs⟩
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf' j hj).trans (hf j hj)⟩

theorem halt_to_next (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (hcode : ∀ q, parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a : TM2.Cfg Γ Λ σ} {v : σ} {s : ∀ k,List (Γ k)}
    (h : Ticks (TM2.step child) n a ⟨none,v,s⟩)
    {b : TM2.Cfg Ω Δ σ} (hb : Related e tag finish a b) :
    ∃ t : ∀ j,List (Ω j), Ticks (TM2.step parent) n b ⟨some (finish v),v,t⟩ ∧
      project e t=s ∧ (∀ j, (∀ k, j≠e.slot k) → t j=b.stk j) := by
  obtain ⟨⟨q,u,t⟩,ht,he,hf⟩ := relocate_run e tag finish child parent hcode h hb
  obtain ⟨hq,hu,hs⟩ := he
  change q=some (finish v) at hq
  change u=v at hu
  subst q
  subst u
  exact ⟨t,ht,hs,hf⟩

end Patience.Orders.Binary.StackLinker
