module
public import Patience.OrdersRadixFactorHeadMachine

/-! # Physical reversal, long-division lift and quotient routing -/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

theorem reverse_raw (l : Bool) (xs : List Bool) (c : Config) :
    run (2*xs.length+1) {setRaw l c xs with phase := .reverseRaw l} =
      {setDividend l (setRaw l c []) (xs.reverse++(divBank l c).dividend) with phase := .divide l} := by
  induction xs generalizing c with
  | nil => cases l <;> cases c <;> rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    have e : run 2 {setRaw l c (x::xs) with phase := .reverseRaw l} =
        {setRaw l (setDividend l c (x::(divBank l c).dividend)) xs with phase := .reverseRaw l} := by
      cases l <;> rfl
    rw [e,ih]
    cases l <;> simp [setRaw,setDividend,divBank,setDivBank,List.reverse_cons,List.append_assoc]

theorem reverse_quotient (l : Bool) (xs : List Bool) (c : Config) :
    run (2*xs.length+1) {setQuotient l c xs with phase := .reverseQ l} =
      {setQuotient l c [] with phase := .restoreQ l,work := xs.reverse++c.work} := by
  induction xs generalizing c with
  | nil => cases l <;> rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    have e : run 2 {setQuotient l c (x::xs) with phase := .reverseQ l} =
        {setQuotient l {c with work := x::c.work} xs with phase := .reverseQ l} := by
      cases l <;> rfl
    rw [e,ih]
    cases l <;> simp [setQuotient,divBank,setDivBank,List.reverse_cons,List.append_assoc]

theorem restore_quotient (l : Bool) (xs : List Bool) (c : Config)
    (tag : FactorDispatchMachine.Tag) (d : List Unit) (qs rs : List Bool) :
    run (2*xs.length+1) {c with phase := .restoreQ l, work := xs, factor := .pending tag d qs rs} =
      { c with
        phase := if l then .reverseRaw false else .dispatch
        work := []
        factor := if l then .pending tag d (xs.reverse++qs) rs else .pending tag d qs (xs.reverse++rs) } := by
  induction xs generalizing qs rs with
  | nil => cases l <;> rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    cases l
    · change run (2*xs.length+1)
        {c with phase := .restoreQ false, work := xs, factor := .pending tag d qs (x::rs)}=_
      rw [ih qs (x::rs)]
      simp [List.reverse_cons,List.append_assoc]
    · change run (2*xs.length+1)
        {c with phase := .restoreQ true, work := xs, factor := .pending tag d (x::qs) rs}=_
      rw [ih (x::qs) rs]
      simp [List.reverse_cons,List.append_assoc]

private theorem division_stutter (q : DivisionMachine.Config) (h : q.pc=.done) (n : ℕ) :
    DivisionMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [DivisionMachine.run,DivisionMachine.step,h,ih]

theorem div_self (l : Bool) (c : Config) (h : (divBank l c).divisor=[]) :
    divWrite l c (divView l c)=c := by
  cases c with
  | mk p rl rr d dl dr w f => cases dl; cases dr; cases l <;> simp_all [divView,divWrite,divBank,setDivBank]

theorem div_write_write (l : Bool) (c : Config) (x y : DivisionMachine.Config) :
    divWrite l (divWrite l c x) y=divWrite l c y := by cases l <;> rfl

theorem run_divide (n : ℕ) (l : Bool) (c : Config) (z : DivisionMachine.Config)
    (hp : c.phase=.divide l) (hb : (divBank l c).divisor=[])
    (h : DivisionMachine.run n (divView l c)=z) :
    ∃ k≤n, run k c=divWrite l c z := by
  induction n generalizing c with
  | zero =>
    change divView l c=z at h
    exact ⟨0,by omega,by rw [←h,div_self l c hb]; rfl⟩
  | succ n ih =>
    by_cases q : (divBank l c).pc=.done
    · have e := division_stutter (divView l c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,div_self l c hb]; rfl⟩
    · let nc := divWrite l c (DivisionMachine.step (divView l c))
      have es : step c=nc := by simp [step,hp,q,nc]
      have hc : nc.phase=.divide l := by cases l <;> exact hp
      have hh : DivisionMachine.run n (divView l nc)=z := by
        rw [show divView l nc=DivisionMachine.step (divView l c) from div_alias _ _ _]
        exact h
      have hh' : (divBank l nc).divisor=[] := by cases l <;> rfl
      obtain ⟨j,hj,hj'⟩ := ih nc hc hh' hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,div_write_write]

private theorem dispatch_stutter (q : FactorDispatchMachine.Config)
    (h : FactorDispatchMachine.done q=true) (n : ℕ) : FactorDispatchMachine.run n q=q := by
  have hs : FactorDispatchMachine.step q=q := by
    cases q with
    | pending t d x y => simp [FactorDispatchMachine.done] at h
    | fixed d c =>
      have hc : c.pc=.done := of_decide_eq_true h
      simp [FactorDispatchMachine.step,FixedFactorMachine.step,hc]
    | paley c =>
      have hc : c.phase=.done := of_decide_eq_true h
      simp [FactorDispatchMachine.step,DecodedPaleyQueryMachine.step,hc]
  induction n with
  | zero => rfl
  | succ n ih => simp [FactorDispatchMachine.run,hs,ih]

theorem run_dispatch (n : ℕ) (c : Config) (q : FactorDispatchMachine.Config)
    (hp : c.phase=.dispatch) (h : FactorDispatchMachine.run n c.factor=q) :
    ∃ k≤n, run k c={c with factor := q} := by
  induction n generalizing c with
  | zero =>
    change c.factor=q at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases d : FactorDispatchMachine.done c.factor=true
    · rw [dispatch_stutter _ d] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let nc := {c with factor := FactorDispatchMachine.step c.factor}
      have es : step c=nc := by simp [step,hp,d,nc]
      obtain ⟨j,hj,hj'⟩ := ih nc hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es]
      exact hj'

end Patience.Orders.Query.RadixFactorHeadMachine
