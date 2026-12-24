module
public import Patience.OrdersRootGateMachine

/-! # Exact quotient-witness site from canonical words
This is exactly the source rootGate Boolean, not a polynomial remainder
algorithm. All preparations, coefficient lookups and final rail
operations occur in the machine's finite-stack transitions. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootGateMachine

open Patience.Orders
open StoredConvolutionFrame

private theorem fan_stutter {A : Type} (c : StackFanoutMachine.Config A) (h : c.pc=.done)
    (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StackFanoutMachine.run,StackFanoutMachine.step,h,ih]

theorem prepare_y (n : ℕ) (c : Config) (z : StackFanoutMachine.Config K)
    (hp : c.phase=.copyY) (h : StackFanoutMachine.run n c.y=z) (ht : z.pc=.done) :
    ∃ k≤n+1, run k c={c with y := z, phase := .convolution true} := by
  induction n generalizing c with
  | zero =>
    change c.y=z at h
    have hx : c.y.pc=.done := by rw [h]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,hx,←h]
  | succ n ih =>
    by_cases q : c.y.pc=.done
    · rw [fan_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with y := StackFanoutMachine.step c.y} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with y := StackFanoutMachine.step c.y} by simp [step,hp,q]]
      exact hj'

def aliasesClean (s : Bool) (c : Config) : Prop :=
  if s then c.square.u.source=[] ∧ c.square.v.source=[] ∧ c.square.index.source=[]
  else c.multiple.index.source=[]

theorem convolution_write_clean (s : Bool) (c : Config) (g : ProductGateMachine.Config) :
    aliasesClean s (convWrite s c g) := by cases s <;> simp [aliasesClean,convWrite]

theorem convolution_self (s : Bool) (c : Config) (h : aliasesClean s c) :
    convWrite s c (convView s c)=c := by
  cases c with
  | mk p y i sq m l o =>
    cases s
    · cases m with
      | mk p u v ix cv ls out => cases ix; simp_all [aliasesClean,convView,convWrite]
    · cases y
      cases sq with
      | mk p u v ix cv ls out => cases u; cases v; cases ix; simp_all [aliasesClean,convView,convWrite]

theorem convolution_write_write (s : Bool) (c : Config) (x y : ProductGateMachine.Config) :
    convWrite s (convWrite s c x) y=convWrite s c y := by
  cases s <;> cases c with | mk p y i sq m l o => cases y; rfl

theorem convolution_run (n : ℕ) (s : Bool) (c : Config) (z : ProductGateMachine.Config)
    (hp : c.phase=.convolution s) (hb : aliasesClean s c)
    (h : ProductGateMachine.run n (convView s c)=z) (ht : handoff z) :
    run (n+1) c={convWrite s c z with phase := if s then .convolution false else .lookup} := by
  induction n generalizing c with
  | zero =>
    change convView s c=z at h
    have ht' : handoff (convView s c) := h ▸ ht
    simp [run,step,hp,ht',←h,convolution_self s c hb]
  | succ n ih =>
    have q : ¬handoff (convView s c) := by
      intro hr
      have e := handoff_first (n+1) (convView s c) hr (h.symm ▸ ht)
      omega
    let nc := convWrite s c (ProductGateMachine.step (convView s c))
    have es : step c=nc := by simp [step,hp,q,nc]
    have ep : nc.phase=.convolution s := by cases s <;> exact hp
    have eh : ProductGateMachine.run n (convView s nc)=z := by
      rw [show convView s nc=ProductGateMachine.step (convView s c) from convolution_alias _ _ _]
      exact h
    change run (n+1) (step c)=_
    rw [es,ih _ ep (convolution_write_clean _ _ _) eh]
    simp [nc,convolution_write_write]

private theorem lookup_stutter (c : TernaryLookupMachine.Config) (h : c.pc=.done)
    (n : ℕ) : TernaryLookupMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TernaryLookupMachine.run,TernaryLookupMachine.step,h,ih]

private theorem lookup_self (c : Config) (h : c.lookup.index=[]) : lookupWrite c (lookupView c)=c := by
  cases c with | mk p y i sq m l o => cases l; simp_all [lookupWrite,lookupView]

private theorem lookup_write_write (c : Config) (x y : TernaryLookupMachine.Config) :
    lookupWrite (lookupWrite c x) y=lookupWrite c y := rfl

theorem prepare_lookup (n : ℕ) (c : Config) (z : TernaryLookupMachine.Config)
    (hp : c.phase=.lookup) (hb : c.lookup.index=[])
    (h : TernaryLookupMachine.run n (lookupView c)=z) (ht : z.pc=.done) :
    ∃ k≤n+1, run k c={lookupWrite c z with phase := .loadSquare} := by
  induction n generalizing c with
  | zero =>
    change lookupView c=z at h
    have hx : c.lookup.pc=.done := by change (lookupView c).pc=.done; rw [h]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,hx,←h,lookup_self c hb]
  | succ n ih =>
    by_cases q : c.lookup.pc=.done
    · have e := lookup_stutter (lookupView c) q (n+1)
      rw [e] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h,lookup_self c hb]
    · let nc := lookupWrite c (TernaryLookupMachine.step (lookupView c))
      have es : step c=nc := by simp [step,hp,q,nc]
      have eh : TernaryLookupMachine.run n (lookupView nc)=z := by
        rw [show lookupView nc=TernaryLookupMachine.step (lookupView c) from lookup_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl eh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,lookup_write_write]

end Patience.Orders.FieldSearch.RootGateMachine
