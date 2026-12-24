module
public import Patience.OrdersCountedStackCompiler

/-! # Register adaptation of literal standard stack programs
The finite register projection and embedding affect finite control only.
Stack operations retain their actual counts and physical bank contents. -/
@[expose] public section
namespace Patience.Orders.Binary.StackRegisterLinker
open Turing CountedStackCompiler ConditionalTM2

variable {K Λ σ τ : Type} {Γ : K → Type}

structure RegisterView (σ τ : Type) where
  get : τ → σ
  put : σ → τ
  get_put : ∀ v,get (put v)=v

def liftStmt (e : RegisterView σ τ) : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ τ
  | .push k f p => .push k (f ∘ e.get) (liftStmt e p)
  | .peek k f p => .peek k (fun v x => e.put (f (e.get v) x)) (liftStmt e p)
  | .pop k f p => .pop k (fun v x => e.put (f (e.get v) x)) (liftStmt e p)
  | .load f p => .load (e.put ∘ f ∘ e.get) (liftStmt e p)
  | .branch f p q => .branch (f ∘ e.get) (liftStmt e p) (liftStmt e q)
  | .goto f => .goto (f ∘ e.get)
  | .halt => .halt

theorem lift_calls (e : RegisterView σ τ) (p : TM2.Stmt Γ Λ σ) :
    stackCalls (liftStmt e p)=stackCalls p := by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    simp only [liftStmt,stackCalls,ih]
  | branch _ _ _ ih ih' => simp only [liftStmt,stackCalls,ih,ih']
  | goto _ | halt => rfl

variable [DecidableEq K]

def liftCfg (e : RegisterView σ τ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ τ :=
  ⟨c.l,e.put c.var,c.stk⟩

theorem lift_aux (e : RegisterView σ τ) (p : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k,List (Γ k)) :
    TM2.stepAux (liftStmt e p) (e.put v) s=liftCfg e (TM2.stepAux p v s) := by
  induction p generalizing v s with
  | push k f p ih =>
    simp only [liftStmt,TM2.stepAux,Function.comp_apply,e.get_put]
    exact ih _ _
  | peek k f p ih | pop k f p ih =>
    simp only [liftStmt,TM2.stepAux,e.get_put]
    exact ih _ _
  | load f p ih =>
    simp only [liftStmt,TM2.stepAux,Function.comp_apply,e.get_put]
    exact ih _ _
  | branch f p q ih ih' =>
    cases h : f v <;> simp only [liftStmt,TM2.stepAux,Function.comp_apply,e.get_put,h,cond]
    · exact ih' _ _
    · exact ih _ _
  | goto f => simp only [liftStmt,TM2.stepAux,liftCfg,Function.comp_apply,e.get_put]
  | halt => rfl

theorem lift_step (e : RegisterView σ τ) (M : Λ → TM2.Stmt Γ Λ σ)
    (a b : TM2.Cfg Γ Λ σ) (h : TM2.step M a=some b) :
    TM2.step (liftStmt e ∘ M) (liftCfg e a)=some (liftCfg e b) := by
  rcases a with ⟨p,v,s⟩
  cases p with
  | none => cases h
  | some p =>
    have h' : TM2.stepAux (M p) v s=b := Option.some.inj h
    simp only [liftCfg,TM2.step,Function.comp_apply]
    rw [lift_aux,h'];rfl

theorem lift_run (e : RegisterView σ τ) (M : Λ → TM2.Stmt Γ Λ σ)
    {n : ℕ} {a b : TM2.Cfg Γ Λ σ} (h : Ticks (TM2.step M) n a b) :
    Ticks (TM2.step (liftStmt e ∘ M)) n (liftCfg e a) (liftCfg e b) := by
  induction h with
  | nil _ => exact .nil _
  | cons h _ ih => exact .cons (lift_step e M _ _ h) ih

end Patience.Orders.Binary.StackRegisterLinker
