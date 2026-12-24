module
public import Patience.OrdersSquareOuterMachine

/-! # Physical initialization, bounded subcalls and exact iterator drives -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareOuterMachine

theorem seed_word (xs : List K) (c : Config) :
    run (3*xs.length+1) {setModulus c xs with phase := .seed} =
      {setModulus (setCandidate c (List.replicate xs.length 0++candidate c)) [] with
        phase := .restore
        scratch := xs.reverse++c.scratch} := by
  induction xs generalizing c with
  | nil =>
    cases c with
    | mk p s i w o =>
      cases s with
      | mk ip si ii iw io =>
        cases si with
        | mk sp si sr sw g sa so =>
          cases g with
          | mk gp gy gi gt gm gl go => cases gy; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    let c' := {setCandidate c (0::candidate c) with scratch := x::c.scratch}
    change run (3*xs.length+1) {setModulus c' xs with phase := .seed}=_
    rw [ih]
    have h : List.replicate xs.length 0++0::candidate c =
        List.replicate (xs.length+1) 0++candidate c := by
      conv_rhs => rw [List.replicate_add]
      simp
    simp only [c',candidate,setModulus,setCandidate,SquareWitnessSelector.setY] at h ⊢
    rw [h]
    simp [List.reverse_cons,List.append_assoc]

theorem restore_modulus (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restore,scratch := xs} =
      {setModulus c (xs.reverse++modulus c) with phase := .test,scratch := []} := by
  induction xs generalizing c with
  | nil =>
    cases c with
    | mk p s i w o =>
      cases s with
      | mk ip si ii iw io =>
        cases si with
        | mk sp si sr sw g sa so =>
          cases g with
          | mk gp gy gi gt gm gl go =>
            cases gm with | mk mp mu mv mi mc ml mo => cases mu; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setModulus c (x::modulus c) with phase := .restore,scratch := xs}=_
    rw [ih]
    simp [setModulus,modulus,List.reverse_cons,List.append_assoc]

theorem seed_input (m x : List K) :
    run (5*m.length+2) (start m x)=testReady m x (List.replicate m.length 0) := by
  let c := start [] x
  let c' := setModulus (setCandidate c (List.replicate m.length 0)) []
  have e₁ := seed_word m c
  have e₂ := restore_modulus m.reverse c'
  rw [List.length_reverse,List.reverse_reverse] at e₂
  change run (5*m.length+2) {setModulus c m with phase := .seed}=_
  rw [show 5*m.length+2=(3*m.length+1)+(2*m.length+1) by omega,run_add,e₁]
  have hz : candidate c=[] := rfl
  have hs : c.scratch=[] := rfl
  simp only [hz,hs,List.append_nil]
  change run (2*m.length+1) {c' with phase := .restore,scratch := m.reverse}=_
  rw [e₂]
  have h : modulus c'=[] := rfl
  rw [h,List.append_nil]
  rfl

private theorem test_stutter (s : SquareWitnessSelector.Config) (h : s.phase=.done)
    (n : ℕ) : SquareWitnessSelector.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SquareWitnessSelector.run,SquareWitnessSelector.step,h,ih]

theorem test_until_done (n : ℕ) (c : Config) (z : SquareWitnessSelector.Config)
    (hp : c.phase=.test) (h : SquareWitnessSelector.run n c.inner=z) :
    ∃ k≤n, run k c={c with inner := z} := by
  induction n generalizing c with
  | zero =>
    change c.inner=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.inner.phase=.done
    · rw [test_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let c' := {c with inner := SquareWitnessSelector.step c.inner}
      have he : step c=c' := by simp [step,hp,q,c']
      obtain ⟨j,hj,hj'⟩ := ih c' hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he]
      exact hj'

theorem clear_witness (xs : List K) (c : Config) :
    run (xs.length+1) {setWitness c xs with phase := .clear} =
      {setWitness c [] with phase := .advance} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {setWitness c xs with phase := .clear}=_
    exact ih

open SquareWitnessSelector (advanceLeft iterator_first)

private theorem iter_self (c : Config) : iterWrite c (iterView c)=c := by
  cases c with
  | mk p s i w o =>
    cases s with
    | mk ip si ii iw io =>
      cases si with
      | mk sp si sr sw g sa so =>
        cases g with | mk gp gy gi gt gm gl go => cases gy; rfl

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

end Patience.Orders.FieldSearch.SquareOuterMachine
