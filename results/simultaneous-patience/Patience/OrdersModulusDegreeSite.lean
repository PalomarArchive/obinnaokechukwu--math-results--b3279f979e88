module
public import Patience.OrdersModulusDegreeRefinement

/-! # Physical cost and cleanup for one actual source degree split -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ModulusDegreeMachine

open Patience.Orders

def degreePrice (a : ℕ) : ℕ :=
  8*a+8+3^a*(SplitFactorRowMachine.productPrice a+18*a+17)

theorem splitPrice_bound {a d : ℕ} (hd : d≤a) :
    3^d*SplitDegreeMachine.sitePrice a d ≤
      3^a*(SplitFactorRowMachine.productPrice a+18*a+17) := by
  let p := SplitFactorRowMachine.productPrice a
  have hr : SplitFactorRowMachine.sitePrice a (a-d)≤p+5*a+7 := by
    unfold SplitFactorRowMachine.sitePrice
    omega
  have hrow := Nat.mul_le_mul_left (3^(a-d)) hr
  have hs : SplitDegreeMachine.sitePrice a d≤(13*a+10)+3^(a-d)*(p+5*a+7) := by
    unfold SplitDegreeMachine.sitePrice SplitDegreeMachine.rowBound
    omega
  have hpow : 3^d≤3^a := Nat.pow_le_pow_right (by decide) hd
  have hp := Nat.mul_le_mul_right (13*a+10) hpow
  calc
    _ ≤ 3^d*((13*a+10)+3^(a-d)*(p+5*a+7)) := Nat.mul_le_mul_left _ hs
    _ = 3^d*(13*a+10)+3^a*(p+5*a+7) := by
      rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hd]
    _ ≤ 3^a*(13*a+10)+3^a*(p+5*a+7) := Nat.add_le_add_right hp _
    _ = _ := by dsimp only [p]; ring

def zeroSplit (w : List K) : SplitDegreeMachine.Config :=
  {SplitDegreeMachine.start w [] with phase := .done, out := [true]}

def splitEnd (w : List K) (d : ℕ) (p b last : Bool) : SplitDegreeMachine.Config :=
  if d=0 then zeroSplit w else SplitDegreeMachine.finish w (List.replicate d 0) p b last

theorem split_frame {a : ℕ} (w : Word a) (d : Fin a) :
    ∃ k≤2*d.val+1+3^d.val*SplitDegreeMachine.sitePrice a d.val, ∃ b last,
      SplitDegreeMachine.run k (SplitDegreeMachine.start (TernaryIterator.encode w)
        (List.replicate d.val ())) =
      splitEnd (TernaryIterator.encode w) d.val (Gates.splitRun w d).1 b last := by
  by_cases hd : d.val=0
  · have hp : 0<3^d.val := by positivity
    have hprice : 0<SplitDegreeMachine.sitePrice a d.val := by
      unfold SplitDegreeMachine.sitePrice
      omega
    have hb := Nat.mul_pos hp hprice
    refine ⟨2,by omega,false,false,?_⟩
    simp only [hd,List.replicate_zero,splitEnd,ite_true]
    rfl
  · obtain ⟨k,hk,b,t,h⟩ := SplitDegreeMachine.split_positive_input w d (by omega)
    exact ⟨k,hk,b,t,by simpa only [splitEnd,hd,ite_false] using h⟩

theorem run_degree {a : ℕ} (w : Word a) (d : Fin a) (left : ℕ) (acc : Bool) :
    ∃ k≤degreePrice a,
      run k (ready (TernaryIterator.encode w) d.val (left+1) acc) =
      ready (TernaryIterator.encode w) (d.val+1) left (acc && (Gates.splitRun w d).1) := by
  let ws := TernaryIterator.encode w
  let I := List.replicate d.val ()
  let c := ready ws d.val (left+1) acc
  let c1 := {c with phase := .copyDegree, remaining := List.replicate left ()}
  have e1 : run 1 c=c1 := rfl
  let ic : StackFanoutMachine.Config Unit := ⟨.done,false,I,[],I,[]⟩
  let c2 := {c1 with phase := .test, index := ic}
  obtain ⟨j,hj,ej⟩ := prepare_copy (5*I.length+2) c1 ic rfl (StackFanoutMachine.fanout_single I) rfl
  let bit := (Gates.splitRun w d).1
  obtain ⟨n,hn,b,last,en⟩ := split_frame w d
  let z := splitEnd ws d.val bit b last
  obtain ⟨k,hk,ek⟩ := gate_until_done n c2 z rfl rfl en
  let c3 := splitWrite c2 z
  let c4 := {c3 with phase := .clear, acc := acc && bit, split := {c3.split with out := []}}
  have e4 : run 1 c3=c4 := by
    by_cases h : d.val=0
    · have ht : bit=true := by simp [bit,Gates.splitRun,h]
      simp only [c3,c4,splitWrite,z,splitEnd,h,ite_true,ht]
      rfl
    · simp only [c3,c4,splitWrite,z,splitEnd,h,ite_false]
      rfl
  let base := setResidual c4 []
  let c5 := {base with phase := .advance}
  have h₄ : setResidual base (List.replicate d.val 0)=c4 := by
    by_cases h : d.val=0
    · simp only [base,c4,c3,splitWrite,z,splitEnd,h,ite_true,List.replicate_zero]
      rfl
    · simp only [base,c4,c3,splitWrite,z,splitEnd,h,ite_false]
      rfl
  have e5 : run (d.val+1) c4=c5 := by
    have e := clear_residual (List.replicate d.val 0) base
    rw [List.length_replicate,h₄] at e
    exact e
  have e6 : run 1 c5=ready ws (d.val+1) left (acc && bit) := by
    by_cases h : d.val=0
    · have hi : I=[] := by simp [I,h]
      simp only [c5,base,c4,c3,splitWrite,z,splitEnd,h,ite_true,c2,ic,hi]
      rfl
    · simp only [c5,base,c4,c3,splitWrite,z,splitEnd,h,ite_false]
      rfl
  refine ⟨1+j+k+1+(d.val+1)+1,?_ ,?_⟩
  · have hI : I.length=d.val := List.length_replicate
    have hd := d.isLt
    have hpb := splitPrice_bound (a:=a) (d:=d.val) d.isLt.le
    unfold degreePrice
    omega
  · change run (1+j+k+1+(d.val+1)+1) c=_
    rw [run_add (1+j+k+1+(d.val+1)) 1,run_add (1+j+k+1) (d.val+1),
      run_add (1+j+k) 1,run_add (1+j) k,run_add 1 j,e1,ej]
    change run 1 (run (d.val+1) (run 1 (run k c2)))=_
    rw [ek,e4,e5,e6]

end Patience.Orders.FieldSearch.ModulusDegreeMachine
