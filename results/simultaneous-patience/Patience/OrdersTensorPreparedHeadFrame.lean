module
public import Patience.OrdersTensorNextBoundary

/-! # The actual prepared head carries its reusable numeric frame
In the same physical witness as the source bit/accumulator, the full
old numeric data-bank shape required by the checked restart is known.
-/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

theorem binaryTensor_head_with_frame {w : ℕ} (hw : 3<2^w) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤headPrice w f,
      let s := width fs
      let ds := bits (w+1) s
      let z := run n (start f (bits w i.val) (bits w j.val) ds)
      answered z (factorAt f (i.val/s) (j.val/s)).1
        (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) ds ∧
      numericFrame z (bits (w+1) (i.val%s)) (bits (w+1) (j.val%s)) := by
  obtain ⟨n,hn,h⟩ := head_input_with_frame hw f fs hF i j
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

namespace Patience.Orders.Query.TensorStreamHeadMachine

open Patience.Orders.Binary

theorem prepared_head_with_frame {w : ℕ} (hw : 3<2^w) (s : Bool) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤price w f, ∃ z : RadixFactorHeadMachine.Config,
      let d := width fs
      let b := (factorAt f (i.val/d) (j.val/d)).1
      run n (.load s (bits w i.val) (bits w j.val) (TensorStreamMachine.start
          (TensorStreamMachine.prepared w (f::fs)))) =
        .ready (s == b) (TensorStreamMachine.prepared w fs) z ∧
      RadixFactorHeadMachine.answered z b (bits (w+1) (i.val%d)) (bits (w+1) (j.val%d)) (bits (w+1) d) ∧
      RadixFactorHeadMachine.numericFrame z (bits (w+1) (i.val%d)) (bits (w+1) (j.val%d)) := by
  let t := FactorDispatchMachine.tag f
  let a := FactorDispatchMachine.degree f
  let d := width fs
  let ds := bits (w+1) d
  let src := TensorStreamMachine.prepared w fs
  let xs := bits w i.val
  let ys := bits w j.val
  let input := TensorStreamMachine.start (TensorStreamMachine.prepared w (f::fs))
  let rd : TensorStreamMachine.Config := ⟨.ready t,src,a,ds⟩
  have hp : TensorStreamMachine.run (TensorStreamMachine.transferPrice w f) input=rd :=
    TensorStreamMachine.prepared_record w f fs
  obtain ⟨n,hn,en⟩ := lift_load (TensorStreamMachine.transferPrice w f) s xs ys input rd t rfl hp
  let c := RadixFactorHeadMachine.start f xs ys ds
  have ea : run 1 (.load s xs ys rd)=.head s src c := rfl
  obtain ⟨m,hm,ha,hFrame⟩ := RadixFactorHeadMachine.binaryTensor_head_with_frame hw f fs hF i j
  let z := RadixFactorHeadMachine.run m c
  let b := (factorAt f (i.val/d) (j.val/d)).1
  have hz : RadixFactorHeadMachine.answered z b (bits (w+1) (i.val%d))
      (bits (w+1) (j.val%d)) ds := ha
  obtain ⟨k,hk,ek⟩ := lift_head m s src c z rfl
  have ef : run 1 (.head s src z)=.ready (s==b) src z := by
    simp only [run,step,hz.1,ite_true,hz.2.1]
  refine ⟨n+1+k+1,by unfold price; omega,z,?_,hz,hFrame⟩
  rw [run_add (n+1+k) 1,run_add (n+1) k,run_add n 1,en,ea,ek,ef]

end Patience.Orders.Query.TensorStreamHeadMachine
