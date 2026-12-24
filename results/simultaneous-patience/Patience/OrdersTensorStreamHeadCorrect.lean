module
public import Patience.OrdersTensorStreamHead

/-! # Exact first prepared source step, with both physical tail addresses -/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamHeadMachine

open Patience.Orders.Binary

theorem reader_ready_stable (n : ℕ) (c : TensorStreamMachine.Config)
    (t : FactorDispatchMachine.Tag) (h : c.phase=.ready t) :
    TensorStreamMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : TensorStreamMachine.step c=c := by cases c; simp_all [TensorStreamMachine.step]
    rw [TensorStreamMachine.run,e,ih]

theorem reader_exhausted_stable (n : ℕ) (c : TensorStreamMachine.Config) (h : c.phase=.exhausted) :
    TensorStreamMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : TensorStreamMachine.step c=c := by cases c; simp_all [TensorStreamMachine.step]
    rw [TensorStreamMachine.run,e,ih]

theorem head_done_stable (n : ℕ) (c : RadixFactorHeadMachine.Config) (h : c.phase=.done) :
    RadixFactorHeadMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : RadixFactorHeadMachine.step c=c := by simp [RadixFactorHeadMachine.step,h]
    rw [RadixFactorHeadMachine.run,e,ih]

theorem lift_load (n : ℕ) (s : Bool) (xs ys : List Bool) (c z : TensorStreamMachine.Config)
    (t : FactorDispatchMachine.Tag) (hd : z.phase=.ready t) (h : TensorStreamMachine.run n c=z) :
    ∃ k≤n, run k (.load s xs ys c)=.load s xs ys z := by
  induction n generalizing c with
  | zero => exact ⟨0,le_rfl,congrArg (Config.load s xs ys) h⟩
  | succ n ih =>
    cases hc : c.phase with
    | ready u =>
      have e := (reader_ready_stable (n+1) c u hc).symm.trans h
      exact ⟨0,Nat.zero_le _,congrArg (Config.load s xs ys) e⟩
    | exhausted =>
      have e := (reader_exhausted_stable (n+1) c hc).symm.trans h
      have f : TensorStreamMachine.Phase.exhausted=.ready t := hc.symm.trans ((congrArg (·.phase) e).trans hd)
      contradiction
    | _ =>
      obtain ⟨k,hk,he⟩ := ih (TensorStreamMachine.step c) h
      exact ⟨k+1,by omega,by simpa only [run,step,hc] using he⟩

theorem lift_head (n : ℕ) (s : Bool) (src : List TensorStreamMachine.Symbol)
    (c z : RadixFactorHeadMachine.Config) (h : RadixFactorHeadMachine.run n c=z) :
    ∃ k≤n, run k (.head s src c)=.head s src z := by
  induction n generalizing c with
  | zero => exact ⟨0,le_rfl,congrArg (Config.head s src) h⟩
  | succ n ih =>
    by_cases hd : c.phase=.done
    · have e := (head_done_stable (n+1) c hd).symm.trans h
      exact ⟨0,Nat.zero_le _,congrArg (Config.head s src) e⟩
    · obtain ⟨k,hk,he⟩ := ih (RadixFactorHeadMachine.step c) h
      exact ⟨k+1,by omega,by simpa only [run,step,hd,ite_false] using he⟩

/-- One existing binaryTensor cons head plus the XNOR update, with
exact remaining prepared stream, retained machine state, and both
canonical w+1-bit tails. No unbounded reset or second iteration
is asserted about this endpoint. -/
theorem prepared_head_input {w : ℕ} (hw : 3<2^w) (s : Bool) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤price w f, ∃ z : RadixFactorHeadMachine.Config,
      let d := width fs
      let b := (factorAt f (i.val/d) (j.val/d)).1
      run n (.load s (bits w i.val) (bits w j.val) (TensorStreamMachine.start
          (TensorStreamMachine.prepared w (f::fs)))) =
        .ready (s == b) (TensorStreamMachine.prepared w fs) z ∧
      RadixFactorHeadMachine.answered z b (bits (w+1) (i.val%d)) (bits (w+1) (j.val%d)) (bits (w+1) d) := by
  let t := FactorDispatchMachine.tag f
  let a := FactorDispatchMachine.degree f
  let d := width fs
  let ds := bits (w+1) d
  let src := TensorStreamMachine.prepared w fs
  let xs := bits w i.val
  let ys := bits w j.val
  let input := TensorStreamMachine.start (TensorStreamMachine.prepared w (f::fs))
  let rd : TensorStreamMachine.Config := ⟨.ready t,src,a,ds⟩
  have hp : TensorStreamMachine.run (TensorStreamMachine.transferPrice w f) input=rd :=
    TensorStreamMachine.prepared_record w f fs
  obtain ⟨n,hn,en⟩ := lift_load (TensorStreamMachine.transferPrice w f) s xs ys input rd t rfl hp
  let c := RadixFactorHeadMachine.start f xs ys ds
  have ea : run 1 (.load s xs ys rd)=.head s src c := rfl
  obtain ⟨m,hm,ha⟩ := RadixFactorHeadMachine.binaryTensor_head_input hw f fs hF i j
  let z := RadixFactorHeadMachine.run m c
  let b := (factorAt f (i.val/d) (j.val/d)).1
  have hz : RadixFactorHeadMachine.answered z b (bits (w+1) (i.val%d))
      (bits (w+1) (j.val%d)) ds := ha
  obtain ⟨k,hk,ek⟩ := lift_head m s src c z rfl
  have ef : run 1 (.head s src z)=.ready (s==b) src z := by
    simp only [run,step,hz.1,ite_true,hz.2.1]
  refine ⟨n+1+k+1,by unfold price; omega,z,?_,hz⟩
  rw [run_add (n+1+k) 1,run_add (n+1) k,run_add n 1,en,ea,ek,ef]

/-- Empty stream performs one close of the reader and one outer
handoff, leaving the accumulator and both address stacks untouched. -/
theorem empty_input (w : ℕ) (s : Bool) (xs ys : List Bool) :
    run 2 (.load s xs ys (TensorStreamMachine.start (TensorStreamMachine.prepared w []))) =
      .exhausted s xs ys ⟨.exhausted,[],[],[]⟩ := rfl

end Patience.Orders.Query.TensorStreamHeadMachine
