module
public import Patience.OrdersSquareWitnessSelector

/-! # Physical initialization, bounded subcalls and exact iterator drives -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelector

theorem seed_word (xs : List K) (c : Config) :
    run (3*xs.length+1) {setY c xs with phase := .seed} =
      {setY (setCandidate c (List.replicate xs.length 0++candidate c)) [] with
        phase := .restore
        scratch := xs.reverse++c.scratch} := by
  induction xs generalizing c with
  | nil =>
    cases c with
    | mk p s i w o =>
      cases s with
      | mk sp si sr sw g sa so =>
        cases g with
        | mk gp gy gi gt gm gl go => cases gm with | mk mp mu mv mi mc ml mo => cases mv; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    let c' := {setCandidate c (0::candidate c) with scratch := x::c.scratch}
    change run (3*xs.length+1) {setY c' xs with phase := .seed}=_
    rw [ih]
    have h : List.replicate xs.length 0++0::candidate c =
        List.replicate (xs.length+1) 0++candidate c := by
      conv_rhs => rw [List.replicate_add]
      simp
    simp only [c',candidate,setY,setCandidate] at h ⊢
    rw [h]
    simp [List.reverse_cons,List.append_assoc]

theorem restore_y (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restore,scratch := xs} =
      {setY c (xs.reverse++c.scan.gate.y.source) with phase := .test,scratch := []} := by
  induction xs generalizing c with
  | nil =>
    cases c with
    | mk p s i w o =>
      cases s with
      | mk sp si sr sw g sa so =>
        cases g with | mk gp gy gi gt gm gl go => cases gy; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setY c (x::c.scan.gate.y.source) with phase := .restore,scratch := xs}=_
    rw [ih]
    simp [setY,List.reverse_cons,List.append_assoc]

theorem seed_input (m x y : List K) :
    run (5*y.length+2) (start m x y)=testReady m x y (List.replicate y.length 0) := by
  let c := start m x []
  let c' := setY (setCandidate c (List.replicate y.length 0)) []
  have e₁ := seed_word y c
  have e₂ := restore_y y.reverse c'
  rw [List.length_reverse,List.reverse_reverse] at e₂
  change run (5*y.length+2) {setY c y with phase := .seed}=_
  rw [show 5*y.length+2=(3*y.length+1)+(2*y.length+1) by omega,run_add,e₁]
  have hz : candidate c=[] := rfl
  have hs : c.scratch=[] := rfl
  simp only [hz,hs,List.append_nil]
  change run (2*y.length+1) {c' with phase := .restore,scratch := y.reverse}=_
  rw [e₂]
  have h : c'.scan.gate.y.source=[] := rfl
  rw [h,List.append_nil]
  rfl

private theorem test_stutter (s : RootScanMachine.Config) (h : s.phase=.done)
    (n : ℕ) : RootScanMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [RootScanMachine.run,RootScanMachine.step,h,ih]

theorem test_until_done (n : ℕ) (c : Config) (z : RootScanMachine.Config)
    (hp : c.phase=.test) (h : RootScanMachine.run n c.scan=z) :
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
    · let c' := {c with scan := RootScanMachine.step c.scan}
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

/-- Number of actual primitive iterator transitions to the next ready
signal. This decreases exactly once per moving transition. -/
def advanceLeft (t : TernaryIterator.Config) : ℕ :=
  match t.pc with
  | .read _ => 4*t.word.length+2*t.work.length+2
  | .put _ _ => 4*t.word.length+2*t.work.length+5
  | .restore _ => 2*t.work.length+1
  | .replace _ _ => 2*t.work.length+2
  | .ready _ => 0

theorem iterator_first (t : TernaryIterator.Config) (h : 0<advanceLeft t) :
    advanceLeft (TernaryIterator.step t)+1=advanceLeft t := by
  cases e : t.pc with
  | read b =>
    cases ew : t.word <;> simp [TernaryIterator.step,advanceLeft,e,ew]
    omega
  | put b x => simp [TernaryIterator.step,advanceLeft,e]; omega
  | restore b =>
    cases ew : t.work <;> simp [TernaryIterator.step,advanceLeft,e,ew]
    omega
  | replace b x => simp [TernaryIterator.step,advanceLeft,e]
  | ready b => simp [advanceLeft,e] at h

private theorem iter_self (c : Config) : iterWrite c (iterView c)=c := by
  cases c with
  | mk p sc it w o =>
    cases sc with
    | mk sp si sr sw g sa so =>
      cases g with
      | mk gp gy gi gt gm gl go =>
        cases gm with | mk mp mu mv mi mc ml mo => cases mv; rfl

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

end Patience.Orders.FieldSearch.SquareWitnessSelector
