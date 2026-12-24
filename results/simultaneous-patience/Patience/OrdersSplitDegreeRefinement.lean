module
public import Patience.OrdersSplitDegreeMachine

/-! # Unary degree initialization and exact physical subcall drivers -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitDegreeMachine

theorem candidate_self (c : Config) : setCandidate c (candidate c)=c := by
  have h : SplitFactorRowMachine.setU c.row (SplitFactorRowMachine.wordU c.row)=c.row :=
    SplitFactorRowMachine.setWords_self c.row
  unfold setCandidate
  rw [show candidate c=SplitFactorRowMachine.wordU c.row from rfl,h]

theorem candidate_write_write (c : Config) (xs ys : List K) :
    setCandidate (setCandidate c xs) ys=setCandidate c ys := rfl

theorem seed_more (xs : List Unit) (c : Config) :
    run (2*xs.length+1) {c with phase := .seedMore,degree := xs} =
      {setCandidate c (List.replicate xs.length 0++candidate c) with phase := .test,degree := []} := by
  induction xs generalizing c with
  | nil =>
    simp [run,step,candidate_self]
  | cons u xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setCandidate c (0::candidate c) with phase := .seedMore,degree := xs}=_
    rw [ih,candidate_write_write]
    have e : List.replicate xs.length 0++0::candidate c =
        List.replicate (xs.length+1) 0++candidate c := by
      conv_rhs => rw [List.replicate_add]
      simp
    change {setCandidate c (List.replicate xs.length 0++0::candidate c) with phase := .test,degree := []}=_
    rw [e]

theorem seed_positive (w : List K) (d : ℕ) (hd : 0<d) :
    run (2*d+1) (start w (List.replicate d ()))=testReady w (List.replicate d 0) true := by
  cases d with
  | zero => omega
  | succ d =>
    let c := start w []
    have e := seed_more (List.replicate (d+1) ()) c
    rw [List.length_replicate] at e
    have hz : candidate c=[] := rfl
    simp only [hz,List.append_nil] at e
    change run (2*d+2) (step (start w (List.replicate (d+1) ())))=_
    change run (2*d+2) (step {c with phase := .seedMore,degree := List.replicate (d+1) ()})=_
    exact e

theorem seed_zero (w : List K) :
    let z := run 2 (start w [])
    z.phase=.done ∧ z.out=[true] := by
  exact ⟨rfl,rfl⟩

private theorem test_stutter (s : SplitFactorRowMachine.Config) (h : s.phase=.done)
    (n : ℕ) : SplitFactorRowMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SplitFactorRowMachine.run,SplitFactorRowMachine.step,h,ih]

theorem test_until_done (n : ℕ) (c : Config) (z : SplitFactorRowMachine.Config)
    (hp : c.phase=.test) (h : SplitFactorRowMachine.run n c.row=z) :
    ∃ k≤n, run k c={c with row := z} := by
  induction n generalizing c with
  | zero =>
    change c.row=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.row.phase=.done
    · rw [test_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let c' := {c with row := SplitFactorRowMachine.step c.row}
      have he : step c=c' := by simp [step,hp,q,c']
      obtain ⟨j,hj,hj'⟩ := ih c' hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he]
      exact hj'

theorem clear_residual (xs : List K) (c : Config) :
    run (xs.length+1) {setResidual c xs with phase := .clear} =
      {setResidual c [] with phase := .advance} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {setResidual c xs with phase := .clear}=_
    exact ih

open SquareWitnessSelector (advanceLeft iterator_first)

private theorem iter_self (c : Config) : iterWrite c (iterView c)=c := by
  change {setCandidate c (candidate c) with iter := c.iter, work := c.work}=c
  rw [candidate_self]

private theorem iter_write_write (c : Config) (s t : TernaryIterator.Config) :
    iterWrite (iterWrite c s) t=iterWrite c t := rfl

theorem advance_run (n : ℕ) (c : Config) (z : TernaryIterator.Config)
    (hp : c.phase=.advance) (hb : advanceLeft (iterView c)=n)
    (h : TernaryIterator.run n (iterView c)=z) :
    run n c=iterWrite c z := by
  induction n generalizing c with
  | zero =>
    change iterView c=z at h
    rw [←h,iter_self]
    rfl
  | succ n ih =>
    have pos : 0<advanceLeft (iterView c) := by omega
    have es : step c=iterWrite c (TernaryIterator.step (iterView c)) := by
      cases e : c.iter with
      | ready b =>
        have hs : advanceLeft (iterView c)=0 := by simp [iterView,advanceLeft,e]
        omega
      | read b => simp [step,hp,e]
      | put b x => simp [step,hp,e]
      | restore b => simp [step,hp,e]
      | replace b x => simp [step,hp,e]
    let next := iterWrite c (TernaryIterator.step (iterView c))
    have ha : advanceLeft (iterView next)=n := by
      rw [show iterView next=TernaryIterator.step (iterView c) from iterator_alias _ _]
      have hprice := iterator_first _ pos
      omega
    have hh : TernaryIterator.run n (iterView next)=z := by
      rw [show iterView next=TernaryIterator.step (iterView c) from iterator_alias _ _]
      exact h
    change run n (step c)=_
    rw [es]
    change run n next=_
    have hphase : next.phase=.advance := hp
    rw [ih next hphase ha hh]
    simp [next,iter_write_write]

end Patience.Orders.FieldSearch.SplitDegreeMachine
