module
public import Patience.OrdersModulusDegreeMachine

/-! # Physical degree initialization and subcall refinement -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ModulusDegreeMachine

open Patience.Orders

private theorem target_place_place (c : Config) (xs ys : List K) :
    setWord (setWord c xs) ys=setWord c ys := rfl

private theorem target_self (c : Config) : setWord c (word c)=c := by
  have h : SplitFactorRowMachine.setW c.split.row (SplitFactorRowMachine.wordW c.split.row)=c.split.row :=
    SplitFactorRowMachine.setWords_self c.split.row
  unfold setWord
  rw [show word c=SplitFactorRowMachine.wordW c.split.row from rfl,h]

theorem count_target (xs : List K) (c : Config) :
    run (3*xs.length+1) {setWord c xs with phase := .seed} =
      {setWord c [] with
        phase := .restore
        scratch := xs.reverse++c.scratch
        remaining := List.replicate xs.length ()++c.remaining} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    let c' := {c with scratch := x::c.scratch, remaining := ()::c.remaining}
    change run (3*xs.length+1) {setWord c' xs with phase := .seed}=_
    rw [ih]
    have h : List.replicate xs.length () ++ ()::c.remaining =
        List.replicate (xs.length+1) ()++c.remaining := by
      conv_rhs => rw [List.replicate_add]
      simp only [List.replicate_one,List.append_assoc,List.singleton_append]
    simp only [c',setWord,List.reverse_cons,List.append_assoc,List.singleton_append,h]

theorem restore_target (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restore, scratch := xs} =
      {setWord c (xs.reverse++word c) with phase := .next, scratch := []} := by
  induction xs generalizing c with
  | nil => simp [run,step,target_self,List.nil_append]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setWord c (x::word c) with phase := .restore,scratch := xs}=_
    rw [ih,target_place_place]
    simp [List.reverse_cons,List.append_assoc,setWord,word,SplitFactorRowMachine.setW,SplitFactorRowMachine.setWords,SplitFactorRowMachine.wordW,SplitFactorRowMachine.wordU,SplitFactorRowMachine.wordV]

theorem initialize_run (w : List K) :
    run (5*w.length+2) (start w)=ready w 0 w.length true := by
  let c := start []
  have e₁ := count_target w c
  let c' := {setWord c [] with remaining := List.replicate w.length ()}
  have e₂ := restore_target w.reverse c'
  rw [List.length_reverse,List.reverse_reverse] at e₂
  change run (5*w.length+2) {setWord c w with phase := .seed}=_
  rw [show 5*w.length+2=(3*w.length+1)+(2*w.length+1) by omega,run_add,e₁]
  have hs : c.scratch=[] := rfl
  have hr : c.remaining=[] := rfl
  simp only [hs,hr,List.append_nil]
  change run (2*w.length+1) {c' with phase := .restore,scratch := w.reverse}=_
  rw [e₂]
  have hw : word c'=[] := rfl
  rw [hw,List.append_nil]
  rfl

private theorem copy_stutter {A : Type} (c : StackFanoutMachine.Config A) (h : c.pc=.done)
    (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StackFanoutMachine.run,StackFanoutMachine.step,h,ih]

theorem prepare_copy (n : ℕ) (c : Config) (z : StackFanoutMachine.Config Unit)
    (hp : c.phase=.copyDegree) (h : StackFanoutMachine.run n c.index=z) (ht : z.pc=.done) :
    ∃ k≤n+1, run k c={c with index := z, phase := .test} := by
  induction n generalizing c with
  | zero =>
    change c.index=z at h
    have hx : c.index.pc=.done := by rw [h]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,hx,←h]
  | succ n ih =>
    by_cases q : c.index.pc=.done
    · rw [copy_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with index := StackFanoutMachine.step c.index} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with index := StackFanoutMachine.step c.index} by simp [step,hp,q]]
      exact hj'

private theorem gate_stutter (g : SplitDegreeMachine.Config) (h : g.phase=.done)
    (n : ℕ) : SplitDegreeMachine.run n g=g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SplitDegreeMachine.run,SplitDegreeMachine.step,h,ih]

private theorem gate_self (c : Config) (h : c.split.degree=[]) :
    splitWrite c (splitView c)=c := by
  cases c with
  | mk p g i r s a o => cases g; cases i; simp_all [splitWrite,splitView]

private theorem gate_write_write (c : Config) (x y : SplitDegreeMachine.Config) :
    splitWrite (splitWrite c x) y=splitWrite c y := by
  cases c with | mk p g i r s a o => cases i; rfl

theorem gate_until_done (n : ℕ) (c : Config) (z : SplitDegreeMachine.Config)
    (hp : c.phase=.test) (hb : c.split.degree=[])
    (h : SplitDegreeMachine.run n (splitView c)=z) :
    ∃ k≤n, run k c=splitWrite c z := by
  induction n generalizing c with
  | zero =>
    change splitView c=z at h
    exact ⟨0,by omega,by rw [←h,gate_self c hb]; rfl⟩
  | succ n ih =>
    by_cases q : c.split.phase=.done
    · have e := gate_stutter (splitView c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,gate_self c hb]; rfl⟩
    · let nc := splitWrite c (SplitDegreeMachine.step (splitView c))
      have he : step c=nc := by simp [step,hp,q,nc]
      have hh : SplitDegreeMachine.run n (splitView nc)=z := by
        rw [show splitView nc=SplitDegreeMachine.step (splitView c) from split_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he,hj']
      simp [nc,gate_write_write]


theorem clear_residual (xs : List K) (c : Config) :
    run (xs.length+1) {setResidual c xs with phase := .clear} =
      {setResidual c [] with phase := .advance} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {setResidual c xs with phase := .clear}=_
    exact ih

end Patience.Orders.FieldSearch.ModulusDegreeMachine
