module
public import Patience.OrdersStackLinker

/-! # Retag an active standard stack-machine trace

A child trace which still ends active has no halted intermediate states.
An enclosing driver may therefore replace each child's park-to-halt
transition by a new continuation without changing any earlier step. -/
@[expose] public section
namespace Patience.Orders.Binary.StackActiveRetag
open Turing StackLinker
open ConditionalTM2 (Ticks)

variable {K Λ Δ σ : Type} {Γ : K → Type} [DecidableEq K]

def layout : Layout Γ Γ :=
  ⟨⟨id,Function.injective_id⟩,fun _ => Equiv.refl _⟩

omit [DecidableEq K] in
theorem project_eq (s : ∀ k,List (Γ k)) : project layout s=s := by
  funext k
  change List.map id (s k)=s k
  exact List.map_id _

def tagCfg (tag : Λ → Δ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Δ σ :=
  ⟨c.l.map tag,c.var,c.stk⟩

theorem active_of_active {M : Λ → TM2.Stmt Γ Λ σ}
    {a z : TM2.Cfg Γ Λ σ} {n : ℕ}
    (h : Ticks (TM2.step M) n a z) (hz : z.l.isSome) : a.l.isSome := by
  cases h with
  | nil => exact hz
  | cons h _ =>
    cases a with
    | mk l v s => cases l with
      | none => cases h
      | some => rfl

theorem copy_active (tag : Λ → Δ) (finish : σ → Δ)
    (M : Λ → TM2.Stmt Γ Λ σ) (P : Δ → TM2.Stmt Γ Δ σ)
    (code : ∀ (q : Λ) (v : σ) (s : ∀ k,List (Γ k)),
      (TM2.stepAux (M q) v s).l.isSome →
        P (tag q)=relocate layout tag finish (M q))
    {a z : TM2.Cfg Γ Λ σ} {n : ℕ}
    (h : Ticks (TM2.step M) n a z) (hz : z.l.isSome) :
    Ticks (TM2.step P) n (tagCfg tag a) (tagCfg tag z) := by
  induction h with
  | nil a => exact .nil _
  | @cons n a b z ab bz ih =>
    have hb := active_of_active bz hz
    rcases a with ⟨l,v,s⟩
    cases l with
    | none => cases ab
    | some q =>
      refine .cons ?_ (ih hz)
      have eb : TM2.stepAux (M q) v s=b := Option.some.inj ab
      rw [←eb] at hb
      have move := relocate_step layout tag finish (M q) s v
      rw [project_eq,eb] at move
      dsimp only at move
      rw [project_eq] at move
      obtain ⟨lab,var,stk⟩ := move
      rcases b with ⟨bl,bv,bs⟩
      cases bl with
      | none => rw [eb] at hb; cases hb
      | some q' =>
        change some (TM2.stepAux (P (tag q)) v s)=some ⟨some (tag q'),bv,bs⟩
        rw [code q v s hb]
        congr 1
        cases hcur : TM2.stepAux (relocate layout tag finish (M q)) v s with
        | mk p v' s' =>
          rw [hcur] at lab var stk
          change p=some (tag q') at lab
          change v'=bv at var
          change s'=bs at stk
          rw [lab,var,stk]

end Patience.Orders.Binary.StackActiveRetag
