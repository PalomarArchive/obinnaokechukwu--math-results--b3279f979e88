module
public import Patience.OrdersSplitFactorRowSeed

/-! # Reuse the exact physical product call and canonical ternary iterator -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowMachine

private theorem test_stutter (s : ProductScanMachine.Config) (h : s.phase=.done)
    (n : ℕ) : ProductScanMachine.run n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ProductScanMachine.run,ProductScanMachine.step,h,ih]

theorem test_until_done (n : ℕ) (c : Config) (z : ProductScanMachine.Config)
    (hp : c.phase=.test) (h : ProductScanMachine.run n c.scan=z) :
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
    · let c' := {c with scan := ProductScanMachine.step c.scan}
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
  have h : setV c (wordV c)=c := setWords_self c
  unfold iterWrite
  change {setV c (wordV c) with iter := c.iter, iterWork := c.iterWork}=c
  rw [h]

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

end Patience.Orders.FieldSearch.SplitFactorRowMachine
