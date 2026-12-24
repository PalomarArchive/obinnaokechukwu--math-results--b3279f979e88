module
public import Patience.OrdersTensorTailRoutePair

/-! # The actual head leaves only its two remainder banks live
This is the full numeric-frame postcondition of the existing
mixed-radix head; it strengthens the prior Boolean/remainder
projection without changing any source execution.
-/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

def terminalDivider (r : List Bool) : DivisionMachine.Config :=
  ⟨.done,[],[],[],r,[],[],DivisionMachine.cleanInner⟩

def numericFrame (z : Config) (l r : List Bool) : Prop :=
  z.divL=terminalDivider l ∧ z.divR=terminalDivider r ∧ z.work=[] ∧ z.rawL=[] ∧ z.rawR=[]

theorem head_input_with_frame {w : ℕ} (hw : 3<2^w) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤headPrice w f,
      let s := width fs
      let ds := bits (w+1) s
      let z := run n (start f (bits w i.val) (bits w j.val) ds)
      answered z (indexedAt w f (i.val/s) (j.val/s)).1
        (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) ds ∧
        numericFrame z (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) := by
  let s := width fs
  let ds := bits (w+1) s
  let xs := bits w i.val
  let ys := bits w j.val
  let qi := bits w (i.val/s)
  let qj := bits w (j.val/s)
  let ri := bits (w+1) (i.val%s)
  let rj := bits (w+1) (j.val%s)
  let tag := FactorDispatchMachine.tag f
  let deg := FactorDispatchMachine.degree f
  have hs0 : 0<s := width_pos fs
  have hsw : s<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
  have hfw : size f<2^w := (Nat.le_mul_of_pos_right _ hs0).trans_lt hF
  have hi := i.isLt.trans hF
  have hj := j.isLt.trans hF
  have hil : i.val/s<size f := (Nat.div_lt_iff_lt_mul hs0).mpr i.isLt
  have hjl : j.val/s<size f := (Nat.div_lt_iff_lt_mul hs0).mpr j.isLt
  let i' : Fin (size f) := ⟨i.val/s,hil⟩
  let j' : Fin (size f) := ⟨j.val/s,hjl⟩
  let c := start f xs ys ds
  obtain ⟨n,hn,en⟩ := side_input hi hs0 hsw true c tag deg [] [] rfl rfl rfl rfl rfl rfl
  let c1 := sideEnd true c qi ri tag deg [] []
  have hf₁ : c1.factor=.pending tag deg qi [] := by
    change FactorDispatchMachine.Config.pending tag deg (qi++[]) []=_
    simp
  obtain ⟨m,hm,em⟩ := side_input hj hs0 hsw false c1 tag deg qi [] rfl rfl rfl rfl rfl hf₁
  let c2 := sideEnd false c1 qj rj tag deg qi []
  have hf₂ : c2.factor=FactorDispatchMachine.start f qi qj := by
    change FactorDispatchMachine.Config.pending tag deg qi (qj++[])=_
    simp only [List.append_nil]
    rfl
  obtain ⟨t,ht,htd,hto⟩ := FactorDispatchMachine.indexedFactor_input hw f hfw i' j'
  let z := FactorDispatchMachine.run t (FactorDispatchMachine.start f qi qj)
  obtain ⟨p,hp,ep⟩ := run_dispatch t c2 z rfl (by rw [hf₂])
  let c3 := {c2 with factor := z}
  have hout : FactorDispatchMachine.output z = [(indexedAt w f (i.val/s) (j.val/s)).1] := by
    simp only [indexedAt,hil,hjl,dite_true]
    exact hto
  have e4 : run 1 c3={c3 with phase := .done} := by
    have hd : FactorDispatchMachine.done c3.factor=true := htd
    simp only [run,step,show c3.phase=.dispatch from rfl,hd,ite_true]
  refine ⟨n+m+p+1,by unfold headPrice; omega,?_⟩
  change answered (run (n+m+p+1) c) _ ri rj ds ∧ numericFrame (run (n+m+p+1) c) ri rj
  rw [run_add (n+m+p) 1,run_add (n+m) p,run_add n m,en]
  change answered (run 1 (run p (run m c1))) _ ri rj ds ∧
    numericFrame (run 1 (run p (run m c1))) ri rj
  rw [em]
  change answered (run 1 (run p c2)) _ ri rj ds ∧ numericFrame (run 1 (run p c2)) ri rj
  rw [ep]
  change answered (run 1 c3) _ ri rj ds ∧ numericFrame (run 1 c3) ri rj
  rw [e4]
  exact ⟨⟨rfl,hout,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end Patience.Orders.Query.RadixFactorHeadMachine
