module
public import Patience.OrdersRadixFactorHeadSide

/-! # Exact physical first factor and both tail coordinates -/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

def headPrice (w : ℕ) (f : Factor) : ℕ := 2*sidePrice w+FactorDispatchMachine.factorPrice w f+1

def answered (z : Config) (b : Bool) (ri rj ds : List Bool) : Prop :=
  z.phase=.done ∧ FactorDispatchMachine.output z.factor=[b] ∧
    z.divL.remainder=ri ∧ z.divR.remainder=rj ∧ z.divisor=ds

/-- One actual physical mixed-radix head, from two valid w-bit addresses,
the supplied encoded suffix width, and one prepared factor. It returns
the exact head Boolean and both exact padded binary tail remainders.
No remainder bank is silently truncated or copied between calls. -/
theorem head_input {w : ℕ} (hw : 3<2^w) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤headPrice w f,
      let s := width fs
      let ds := bits (w+1) s
      let z := run n (start f (bits w i.val) (bits w j.val) ds)
      answered z (indexedAt w f (i.val/s) (j.val/s)).1
        (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) ds := by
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
  change answered (run (n+m+p+1) c) _ ri rj ds
  rw [run_add (n+m+p) 1,run_add (n+m) p,run_add n m,en]
  change answered (run 1 (run p (run m c1))) _ _ _ _
  rw [em]
  change answered (run 1 (run p c2)) _ _ _ _
  rw [ep]
  change answered (run 1 c3) _ _ _ _
  rw [e4]
  exact ⟨rfl,hout,rfl,rfl,rfl⟩

/-- At a valid tensor head, the legacy binaryTensor's factorAt read has
the same physical bit. This does not execute the tail recursion. -/
theorem binaryTensor_head_input {w : ℕ} (hw : 3<2^w) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤headPrice w f,
      let s := width fs
      let ds := bits (w+1) s
      let z := run n (start f (bits w i.val) (bits w j.val) ds)
      answered z (factorAt f (i.val/s) (j.val/s)).1
        (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) ds := by
  obtain ⟨n,hn,h⟩ := head_input hw f fs hF i j
  let s := width fs
  have hs0 : 0<s := width_pos fs
  have hfw : size f<2^w := (Nat.le_mul_of_pos_right _ hs0).trans_lt hF
  have hil : i.val/s<size f := (Nat.div_lt_iff_lt_mul hs0).mpr i.isLt
  have hjl : j.val/s<size f := (Nat.div_lt_iff_lt_mul hs0).mpr j.isLt
  have e : (indexedAt w f (i.val/s) (j.val/s)).1=(factorAt f (i.val/s) (j.val/s)).1 := by
    simp only [indexedAt,factorAt,hil,hjl,dite_true,countedFactor_correct]
    exact (indexedFactor_spec w (size f) hw f hfw
      (fun k h => by rw [h]; change 3^(2*k+1)≤3^(2*k+1)+1; omega) _ _).1
  dsimp only at h ⊢
  change (indexedAt w f (i.val/width fs) (j.val/width fs)).1=_ at e
  exact ⟨n,hn,by simpa only [e] using h⟩

end Patience.Orders.Query.RadixFactorHeadMachine
