module
public import Patience.OrdersCountedModulusMachine

/-! # Physical zero-word initialization and executable iterator dispatch -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusMachine

theorem candidate_self (c : Config) : setCandidate c (candidate c)=c := by
  have h : SplitFactorRowMachine.setW c.scan.split.row (SplitFactorRowMachine.wordW c.scan.split.row)=c.scan.split.row :=
    SplitFactorRowMachine.setWords_self c.scan.split.row
  unfold setCandidate ModulusDegreeMachine.setWord
  rw [show candidate c=SplitFactorRowMachine.wordW c.scan.split.row from rfl,h]

theorem candidate_set_set (c : Config) (xs ys : List K) :
    setCandidate (setCandidate c xs) ys=setCandidate c ys := rfl

theorem seed_word (xs : List Unit) (c : Config) :
    run (2*xs.length+1) {c with phase := .seed, degree := xs} =
      {setCandidate c (List.replicate xs.length 0++candidate c) with phase := .test, degree := []} := by
  induction xs generalizing c with
  | nil => simp [run,step,candidate_self]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setCandidate c (0::candidate c) with phase := .seed,degree := xs}=_
    rw [ih,candidate_set_set]
    have e : List.replicate xs.length 0++0::candidate c =
        List.replicate (xs.length+1) 0++candidate c := by
      conv_rhs => rw [List.replicate_add]
      simp
    change {setCandidate c (List.replicate xs.length 0++0::candidate c) with phase := .test,degree := []}=_
    rw [e]

theorem seed_input (a : ℕ) :
    run (2*a+1) (start (List.replicate a ()))=testReady (List.replicate a 0) := by
  let c := start []
  have e := seed_word (List.replicate a ()) c
  rw [List.length_replicate] at e
  have hz : candidate c=[] := rfl
  simp only [hz,List.append_nil] at e
  exact e

private theorem test_stutter (s : ModulusDegreeMachine.Config) (h : s.phase=.done)
    (n : ℕ) : ModulusDegreeMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ModulusDegreeMachine.run,ModulusDegreeMachine.step,h,ih]

theorem test_until_done (n : ℕ) (c : Config) (z : ModulusDegreeMachine.Config)
    (hp : c.phase=.test) (h : ModulusDegreeMachine.run n c.scan=z) :
    ∃ k≤n, run k c={c with scan := z} := by
  induction n generalizing c with
  | zero =>
    change c.scan=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.scan.phase=.done
    · rw [test_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let c' := {c with scan := ModulusDegreeMachine.step c.scan}
      have he : step c=c' := by simp [step,hp,q,c']
      obtain ⟨j,hj,hj'⟩ := ih c' hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he]
      exact hj'

def setIndex (c : Config) (xs : List Unit) : Config :=
  {c with scan := {c.scan with index := {c.scan.index with source := xs}}}

theorem clear_index (xs : List Unit) (c : Config) :
    run (xs.length+1) {setIndex c xs with phase := .clear} =
      {setIndex c [] with phase := .advance} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {setIndex c xs with phase := .clear}=_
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
      rw [show iterView next=TernaryIterator.step (iterView c) from iter_alias _ _]
      have hprice := iterator_first _ pos
      omega
    have hh : TernaryIterator.run n (iterView next)=z := by
      rw [show iterView next=TernaryIterator.step (iterView c) from iter_alias _ _]
      exact h
    change run n (step c)=_
    rw [es]
    change run n next=_
    have hphase : next.phase=.advance := hp
    rw [ih next hphase ha hh]
    simp [next,iter_write_write]

end Patience.Orders.FieldSearch.CountedModulusMachine
