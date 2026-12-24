module
public import Patience.OrdersFullFieldRefinement

/-! # Physical equal and unequal branches after selecting a modulus -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldMachine

def squareBound (a : ℕ) : ℕ := 5*a+2+3^a*SquareOuterMachine.outerPrice a

def answered (c : Config) (b : Bool) (xs ys : List K) : Prop :=
  c.phase=.done ∧ c.out=[b] ∧ c.dif.left=xs ∧ c.dif.right=ys

theorem square_answer {a : ℕ} (m x : Word a) (c : Config)
    (hp : c.phase=.square) (hb₁ : SquareOuterMachine.modulus c.sq=[])
    (hb₂ : squareX c.sq=[]) (ho : c.out=[])
    (hs : squareView c=SquareOuterMachine.start (TernaryIterator.encode m) (TernaryIterator.encode x)) :
    ∃ k≤squareBound a+2,
      answered (run k c) (Gates.squareRun m x).1 c.dif.left c.dif.right := by
  obtain ⟨n,hn,hd,hout⟩ := SquareOuterMachine.squareRun_bit_input m x
  let z := SquareOuterMachine.run n (squareView c)
  have hdone : z.phase=.done := by dsimp only [z]; rwa [hs]
  have hbit : z.out=[(Gates.squareRun m x).1] := by dsimp only [z]; rwa [hs]
  obtain ⟨j,hj,ej⟩ := run_square n c z hp hb₁ hb₂ rfl
  refine ⟨j+2,by unfold squareBound; omega,?_⟩
  rw [run_add j 2,ej]
  simp [answered,run,step,squareWrite,hp,hdone,hbit,ho,setSquareX,SquareOuterMachine.setModulus]

/-- With two present canonical operands and an already selected modulus,
execute the literal fullField equality and unequal branches. -/
theorem present_answer {a : ℕ} (m u v : Word a) (mdl : CountedModulusMachine.Config)
    (hm : CountedModulusMachine.candidate mdl=TernaryIterator.encode m) :
    ∃ k≤squareBound a+19*a+11,
      let c := {start (List.replicate a ()) (some (TernaryIterator.encode u))
          (some (TernaryIterator.encode v)) with phase := .same, mdl := mdl}
      answered (run k c)
        (if (Gates.same u v).1 then false else (Gates.squareRun m (Gates.difference u v)).1)
        (TernaryIterator.encode u) (TernaryIterator.encode v) := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let c := {start (List.replicate a ()) (some xs) (some ys) with phase := .same, mdl := mdl}
  let b := (Gates.same u v).1
  let q : TernarySameMachine.Config := ⟨.done,xs,ys,[],[],[b]⟩
  obtain ⟨j,hj,ej⟩ := run_same (8*a+4) c q rfl rfl rfl (TernarySameMachine.same_input u v)
  let c1 := sameWrite c q
  cases eb : b
  · let c2 := {c1 with phase := .difference}
    have e2 : run 1 c1=c2 := by simp [run,step,c1,c2,sameWrite,c,q,eb]
    let ds := TernaryIterator.encode (Gates.difference u v)
    let df : TernaryDifferenceMachine.Config := ⟨.done,xs,ys,[],[],[],ds⟩
    obtain ⟨n,hn,en⟩ := run_difference (11*a+3) c2 df rfl (TernaryDifferenceMachine.difference_run u v)
    let c3 := {c2 with dif := df}
    let c4 := {c3 with phase := .square}
    have e4 : run 1 c3=c4 := rfl
    have hview : squareView c4=SquareOuterMachine.start (TernaryIterator.encode m) ds := by
      change setSquareX (SquareOuterMachine.setModulus (SquareOuterMachine.start [] [])
        (CountedModulusMachine.candidate mdl)) ds=_
      rw [hm]
      rfl
    obtain ⟨r,hr,er⟩ := square_answer m (Gates.difference u v) c4 rfl rfl rfl rfl hview
    refine ⟨j+1+n+1+r,by omega,?_⟩
    change answered (run (j+1+n+1+r) c)
      (if b then false else (Gates.squareRun m (Gates.difference u v)).1) xs ys
    simp only [eb,Bool.false_eq_true,ite_false]
    rw [run_add (j+1+n+1) r,run_add (j+1+n) 1,run_add (j+1) n,run_add j 1,ej]
    change answered (run r (run 1 (run n (run 1 c1)))) _ _ _
    rw [e2,en]
    change answered (run r (run 1 c3)) _ _ _
    rw [e4]
    exact er
  · refine ⟨j+2,by omega,?_⟩
    change answered (run (j+2) c)
      (if b then false else (Gates.squareRun m (Gates.difference u v)).1) xs ys
    simp only [eb,ite_true]
    rw [run_add j 2,ej]
    change answered (run 2 c1) false xs ys
    simp [answered,run,step,c1,sameWrite,c,q,eb,start,TernaryDifferenceMachine.start]

end Patience.Orders.FieldSearch.FullFieldMachine
