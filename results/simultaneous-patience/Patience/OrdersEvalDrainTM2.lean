module
public import Patience.OrdersInventoryDrainTM2
public import Patience.OrdersStackActiveLinker

/-! Link an actual active finite-stack evaluation to its charged physical
scratch drain, without moving a single evaluation bank at the handoff. -/
@[expose] public section
namespace Patience.Orders.Binary.EvalDrainTM2
open Turing Function StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler
variable {J L V : Type} {Γ : J → Type} [DecidableEq J]
abbrev Stacks := ∀ j,List (Γ j)
abbrev Phase (inventory : List J) := L ⊕ InventoryDrainTM2.Phase inventory
abbrev Cfg (inventory : List J) := TM2.Cfg Γ (Phase (L:=L) inventory) (Option V)
abbrev Stmt (inventory : List J) := TM2.Stmt Γ (Phase (L:=L) inventory) (Option V)

def identLayout : Layout Γ Γ := ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl _⟩

omit [DecidableEq J] in
theorem proj_ident (s : Stacks (Γ:=Γ)) : project identLayout s=s := by
  funext j
  change List.map id _=_
  rw [List.map_id_fun]; rfl

def machine (inventory : List J) (marker : V) (isEnd : L → Bool)
    (M : L → TM2.Stmt Γ L (Option V)) : Phase (L:=L) inventory → Stmt (Γ:=Γ) (L:=L) (V:=V) inventory
  | .inl p =>
    if isEnd p then .goto (fun _=>.inr 0) else
      relocate identLayout Sum.inl (fun _=>.inr 0) (M p)
  | .inr i =>
    if i.val=inventory.length then .halt else
      relocate identLayout Sum.inr (fun _=>.inr ⟨inventory.length,by omega⟩)
        (InventoryDrainTM2.machine inventory marker i)

omit [DecidableEq J] in
theorem stack_calls (inventory : List J) (marker : V) (isEnd : L → Bool)
    (M : L → TM2.Stmt Γ L (Option V)) (B : ℕ) (hB : ∀ p,stackCalls (M p)≤B)
    (p : Phase (L:=L) inventory) : stackCalls (machine inventory marker isEnd M p)≤max B 1 := by
  cases p with
  | inl p =>
    simp only [machine]; split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (hB p).trans (le_max_left ..)
  | inr p =>
    simp only [machine]; split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (InventoryDrainTM2.stack_calls (Γ:=Γ) inventory marker p).trans (le_max_right ..)

/-- Stack lengths grow by at most the actual transition's stack action
budget; no tape compiler assumptions enter this bound. -/
theorem run_bound (M : L → TM2.Stmt Γ L (Option V))
    {a z : TM2.Cfg Γ L (Option V)} {t : ℕ} (h : Ticks (TM2.step M) t a z)
    (n B : ℕ) (hA : Bounded a.stk n) (hB : ∀ p,stackCalls (M p)≤B) :
    Bounded z.stk (n+t*B) := by
  induction h generalizing n with
  | nil _ => simpa using hA
  | @cons t a u z h hu ih =>
    rcases a with ⟨p,v,s⟩
    cases p with
    | none => cases h
    | some p =>
      have he : TM2.stepAux (M p) v s=u := Option.some.inj h
      have hS : Bounded u.stk (n+B) := by
        rw [←he]; exact bound_mono (statement_size (M p) v n hA) (Nat.add_le_add_left (hB p) n)
      exact bound_mono (ih (n+B) hS) (by rw [Nat.succ_mul]; omega)

private theorem eval_code (inventory : List J) (marker : V) (isEnd : L → Bool)
    (M : L → TM2.Stmt Γ L (Option V)) (hEnd : ∀ p,isEnd p=true → M p=.halt)
    (q : L) (v : Option V) (s : Stacks (Γ:=Γ)) (u : TM2.Cfg Γ L (Option V))
    (h : TM2.step M ⟨some q,v,s⟩=some u) (hu : u.l≠none) :
    machine inventory marker isEnd M (.inl q)=relocate identLayout Sum.inl (fun _=>.inr 0) (M q) := by
  cases he : isEnd q with
  | false => simp [machine,he]
  | true =>
    have hh : TM2.step M ⟨some q,v,s⟩=some ⟨none,v,s⟩ := by rw [TM2.step,hEnd q he]; rfl
    rw [hh] at h
    cases h
    exact False.elim (hu rfl)

private theorem drain_code (inventory : List J) (marker : V) (isEnd : L → Bool)
    (M : L → TM2.Stmt Γ L (Option V)) (q : InventoryDrainTM2.Phase inventory)
    (v : Option V) (s : Stacks (Γ:=Γ)) (u : InventoryDrainTM2.Cfg (Γ:=Γ) (V:=V) inventory)
    (h : TM2.step (InventoryDrainTM2.machine inventory marker) ⟨some q,v,s⟩=some u)
    (hu : u.l≠none) :
    machine inventory marker isEnd M (.inr q)=relocate identLayout Sum.inr
      (fun _=>.inr ⟨inventory.length,by omega⟩) (InventoryDrainTM2.machine inventory marker q) := by
  by_cases he : q.val=inventory.length
  · have hh : TM2.step (InventoryDrainTM2.machine inventory marker) ⟨some q,v,s⟩=some ⟨none,v,s⟩ := by
      simp [TM2.step,InventoryDrainTM2.machine,he,TM2.stepAux]
    rw [hh] at h
    cases h
    exact False.elim (hu rfl)
  · simp [machine,he]

/-- Actual bounded evaluation and cleanup retaining the results and all
external physical owners outside the fixed scratch inventory. -/
theorem eval_drain (inventory : List J) (marker : V) (isEnd : L → Bool)
    (M : L → TM2.Stmt Γ L (Option V)) (hEnd : ∀ p,isEnd p=true → M p=.halt)
    (a z : TM2.Cfg Γ L (Option V)) (p q : L) (ha : a.l=some p) (hz : z.l=some q)
    (hq : isEnd q=true) {t : ℕ} (h : Ticks (TM2.step M) t a z)
    (n B : ℕ) (hA : Bounded a.stk n) (hB : ∀ p,stackCalls (M p)≤B) :
    ∃ k≤t+1+inventory.length*(n+t*B+1), ∃ v : Option V, ∃ s : Stacks (Γ:=Γ),
      Ticks (TM2.step (machine inventory marker isEnd M)) k
        ⟨some (.inl p),a.var,a.stk⟩
        ⟨some (.inr ⟨inventory.length,by omega⟩),v,s⟩ ∧
      Bounded s (n+t*B) ∧
      (∀ j,j∈inventory → s j=[]) ∧ (∀ j,j∉inventory → s j=z.stk j) := by
  have hRel : Related identLayout (Sum.inl : L → Phase (L:=L) inventory) (fun _=>.inr 0) a
      ⟨some (.inl p),a.var,a.stk⟩ := by
    refine ⟨?_,rfl,proj_ident _⟩
    simp [Label,ha]
  obtain ⟨d,hD,hP,_⟩ := relocate_active identLayout Sum.inl (fun _=>.inr 0) M
      (machine inventory marker isEnd M) (eval_code inventory marker isEnd M hEnd) h
      (by rw [hz]; simp) hRel
  have hS : d.stk=z.stk := by
    have he := hP.2.2
    rw [proj_ident] at he
    exact he
  have hD' : d=⟨some (.inl q),z.var,z.stk⟩ := by
    rcases d with ⟨pc,r,s⟩
    obtain ⟨hp,hv,_⟩ := hP
    simp [Label,hz] at hp
    change r=z.var at hv
    change s=z.stk at hS
    subst pc; subst r; subst s; rfl
  rw [hD'] at hD
  have hSwitch : Ticks (TM2.step (machine inventory marker isEnd M)) 1
      ⟨some (.inl q),z.var,z.stk⟩ ⟨some (.inr 0),z.var,z.stk⟩ := by
    apply ticks_one
    simp [TM2.step,machine,hq,TM2.stepAux]
  have hBound := run_bound M h n B hA hB
  obtain ⟨l,hl,u,s,hU,hSB,hEmpty,hFrame⟩ :=
    InventoryDrainTM2.drain_all inventory marker (n+t*B) z.stk z.var hBound
  have hRel' : Related identLayout (Sum.inr : InventoryDrainTM2.Phase inventory → Phase (L:=L) inventory) (fun _=>.inr ⟨inventory.length,by omega⟩)
      ⟨some 0,z.var,z.stk⟩ ⟨some (.inr 0),z.var,z.stk⟩ := ⟨rfl,rfl,proj_ident _⟩
  obtain ⟨e,hE,hP',_⟩ := relocate_active identLayout Sum.inr (fun _=>.inr ⟨inventory.length,by omega⟩)
      (InventoryDrainTM2.machine inventory marker) (machine inventory marker isEnd M)
      (drain_code inventory marker isEnd M) hU (by simp) hRel'
  have he : e=⟨some (.inr ⟨inventory.length,by omega⟩),u,s⟩ := by
    rcases e with ⟨pc,r,b⟩
    obtain ⟨hp,hv,hs⟩ := hP'
    simp only [Label] at hp
    change r=u at hv
    rw [proj_ident] at hs
    change b=s at hs
    subst pc; subst r; subst b; rfl
  rw [he] at hE
  exact ⟨t+1+l,Nat.add_le_add_left hl _,u,s,ticks_join (ticks_join hD hSwitch) hE,hSB,hEmpty,hFrame⟩
end Patience.Orders.Binary.EvalDrainTM2
