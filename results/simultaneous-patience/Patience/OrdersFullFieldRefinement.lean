module
public import Patience.OrdersFullFieldMachine

/-! # Lift checked subroutines into their actual fullField stack banks -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldMachine

private theorem mdl_stutter (q : CountedModulusMachine.Config) (h : q.phase=.done) (n : ℕ) :
    CountedModulusMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CountedModulusMachine.run,CountedModulusMachine.step,h,ih]

theorem run_modulus (n : ℕ) (c : Config) (z : CountedModulusMachine.Config)
    (hp : c.phase=.modulus) (h : CountedModulusMachine.run n c.mdl=z) :
    ∃ k≤n, run k c={c with mdl := z} := by
  induction n generalizing c with
  | zero =>
    change c.mdl=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.mdl.phase=.done
    · rw [mdl_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let nc := {c with mdl := CountedModulusMachine.step c.mdl}
      have es : step c=nc := by simp [step,hp,q,nc]
      obtain ⟨j,hj,hj'⟩ := ih nc hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es]
      exact hj'

private theorem dif_stutter (q : TernaryDifferenceMachine.Config) (h : q.pc=.done) (n : ℕ) :
    TernaryDifferenceMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TernaryDifferenceMachine.run,TernaryDifferenceMachine.step,h,ih]

theorem run_difference (n : ℕ) (c : Config) (z : TernaryDifferenceMachine.Config)
    (hp : c.phase=.difference) (h : TernaryDifferenceMachine.run n c.dif=z) :
    ∃ k≤n, run k c={c with dif := z} := by
  induction n generalizing c with
  | zero =>
    change c.dif=z at h
    refine ⟨0,by omega,?_⟩
    rw [←h]
    cases c; rfl
  | succ n ih =>
    by_cases q : c.dif.pc=.done
    · rw [dif_stutter _ q] at h
      refine ⟨0,by omega,?_⟩
      rw [←h]
      cases c; rfl
    · let nc := {c with dif := TernaryDifferenceMachine.step c.dif}
      have es : step c=nc := by simp [step,hp,q,nc]
      obtain ⟨j,hj,hj'⟩ := ih nc hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es]
      exact hj'


theorem same_self (c : Config) (h₁ : c.eq.left=[]) (h₂ : c.eq.right=[]) :
    sameWrite c (sameView c)=c := by
  cases c with
  | mk p l r m e d q o => cases e; cases d; simp_all [sameWrite,sameView]

theorem same_write_write (c : Config) (x y : TernarySameMachine.Config) :
    sameWrite (sameWrite c x) y=sameWrite c y := rfl

theorem square_self (c : Config) (h₁ : SquareOuterMachine.modulus c.sq=[])
    (h₂ : squareX c.sq=[]) : squareWrite c (squareView c)=c := by
  have hm : CountedModulusMachine.setCandidate c.mdl (CountedModulusMachine.candidate c.mdl)=c.mdl :=
    CountedModulusMachine.candidate_self c.mdl
  let z := squareView c
  have hz₁ : SquareOuterMachine.modulus z=CountedModulusMachine.candidate c.mdl := rfl
  have hz₂ : squareX z=c.dif.output := rfl
  have hz₃ : setSquareX (SquareOuterMachine.setModulus z []) []=c.sq := by
    dsimp only [z,squareView]
    have hs : setSquareX (SquareOuterMachine.setModulus (setSquareX
        (SquareOuterMachine.setModulus c.sq (CountedModulusMachine.candidate c.mdl)) c.dif.output) []) [] =
        setSquareX (SquareOuterMachine.setModulus c.sq []) [] := rfl
    rw [hs]
    have e₁ := congrArg (fun ms => setSquareX (SquareOuterMachine.setModulus c.sq ms) []) h₁.symm
    rw [e₁]
    have e₂ := congrArg (setSquareX (SquareOuterMachine.setModulus c.sq (SquareOuterMachine.modulus c.sq))) h₂.symm
    rw [e₂]
    generalize c.sq = t
    cases t with
    | mk p i it w o =>
      cases i with
      | mk ip s ii iw io =>
        cases s with
        | mk sp ix r sw g sa so =>
          cases g with
          | mk gp y gi gs gm l go =>
            cases l
            cases gm with | mk mp u v mi cv ml mo => cases u; rfl
  change {c with
    mdl := CountedModulusMachine.setCandidate c.mdl (SquareOuterMachine.modulus z)
    dif := {c.dif with output := squareX z}
    sq := setSquareX (SquareOuterMachine.setModulus z []) []}=c
  rw [hz₁,hz₂,hz₃,hm]

theorem square_write_write (c : Config) (x y : SquareOuterMachine.Config) :
    squareWrite (squareWrite c x) y=squareWrite c y := rfl

private theorem eq_stutter (q : TernarySameMachine.Config) (h : q.pc=.done) (n : ℕ) :
    TernarySameMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TernarySameMachine.run,TernarySameMachine.step,h,ih]

theorem run_same (n : ℕ) (c : Config) (z : TernarySameMachine.Config)
    (hp : c.phase=.same) (hb₁ : c.eq.left=[]) (hb₂ : c.eq.right=[])
    (h : TernarySameMachine.run n (sameView c)=z) :
    ∃ k≤n, run k c=sameWrite c z := by
  induction n generalizing c with
  | zero =>
    change sameView c=z at h
    exact ⟨0,by omega,by rw [←h,same_self c hb₁ hb₂]; rfl⟩
  | succ n ih =>
    by_cases q : c.eq.pc=.done
    · have e := eq_stutter (sameView c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,same_self c hb₁ hb₂]; rfl⟩
    · let nc := sameWrite c (TernarySameMachine.step (sameView c))
      have es : step c=nc := by simp [step,hp,q,nc]
      have hh : TernarySameMachine.run n (sameView nc)=z := by
        rw [show sameView nc=TernarySameMachine.step (sameView c) from same_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,same_write_write]

private theorem sq_stutter (q : SquareOuterMachine.Config) (h : q.phase=.done) (n : ℕ) :
    SquareOuterMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SquareOuterMachine.run,SquareOuterMachine.step,h,ih]

theorem run_square (n : ℕ) (c : Config) (z : SquareOuterMachine.Config)
    (hp : c.phase=.square) (hb₁ : SquareOuterMachine.modulus c.sq=[]) (hb₂ : squareX c.sq=[])
    (h : SquareOuterMachine.run n (squareView c)=z) :
    ∃ k≤n, run k c=squareWrite c z := by
  induction n generalizing c with
  | zero =>
    change squareView c=z at h
    exact ⟨0,by omega,by rw [←h,square_self c hb₁ hb₂]; rfl⟩
  | succ n ih =>
    by_cases q : c.sq.phase=.done
    · have e := sq_stutter (squareView c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,square_self c hb₁ hb₂]; rfl⟩
    · let nc := squareWrite c (SquareOuterMachine.step (squareView c))
      have es : step c=nc := by simp [step,hp,q,nc]
      have hh : SquareOuterMachine.run n (squareView nc)=z := by
        rw [show squareView nc=SquareOuterMachine.step (squareView c) from square_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,square_write_write]

end Patience.Orders.FieldSearch.FullFieldMachine
