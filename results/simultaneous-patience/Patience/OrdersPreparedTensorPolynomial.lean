module
public import Patience.OrdersPreparedTensorBound

/-! # Physical selected factor stream has polynomial running time
This algebra expands the prices of the proved finite-stack transitions
already used by the prepared execution. It does not use the distinct
arithmetic gate subtotal and does not construct the prepared input.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorPreparedTrace

open Patience.Orders Patience.Orders.Binary Patience.Orders.FieldSearch

def physicalPrice (w a p : ℕ) : ℕ :=
  let D := 22*w^2+42*w+8
  let P := (a+1)*(32*a+45)+5*a+5
  let M := 2*a+1+p*(a*(8*a+8+p*(P+18*a+17))+5*a+4+5*a+6)
  let S := 5*a+2+p*(5*a+2+p*((2*a+1)*(110*a+83)+6*a+5+6*a+7)+5*a+6)
  let F := 6*a+8+2*(5*w+3*a+6+a*(D+3*w+6))+M+S+19*a+12
  9*(2*a+2*(w+1)+3+2*(D+6*w+4)+(1+F)+1+2)+2*(4*w+5)+(w+1)+3+8*w+162

theorem paley_record_price (w j : ℕ) :
    recordStepBound w (.paley j)=physicalPrice w (2*j+1) (3^(2*j+1)) := by
  simp only [recordStepBound,fixedCharge,TensorStreamHeadMachine.price,
    TensorStreamMachine.transferPrice,FactorDispatchMachine.degree,List.length_replicate,
    RadixFactorHeadMachine.headPrice,RadixFactorHeadMachine.sidePrice,
    FactorDispatchMachine.factorPrice,DecodedPaleyQueryMachine.queryPrice,
    PaleyAddressDecodeMachine.decodePrice,PaleyAddressDecodeMachine.digitPrice,
    FullFieldMachine.fieldPrice,FullFieldMachine.modulusBound,FullFieldMachine.squareBound,
    CountedModulusMachine.selectPrice,CountedModulusMachine.testBound,
    ModulusDegreeMachine.degreePrice,SplitFactorRowMachine.productPrice,
    SquareOuterMachine.outerPrice,SquareOuterMachine.innerBound,SquareWitnessSelector.selectPrice,
    SquareWitnessSelector.testBound,TensorRemainderPairMachine.price,TensorRemainderMachine.price,
    DivisionMachine.sameWidth_price,physicalPrice]
  ring

theorem fixed_record_two (w : ℕ) :
    recordStepBound w .two≤physicalPrice w 0 1 := by
  simp only [recordStepBound,fixedCharge,TensorStreamHeadMachine.price,TensorStreamMachine.transferPrice,
    FactorDispatchMachine.degree,List.length_nil,RadixFactorHeadMachine.headPrice,
    RadixFactorHeadMachine.sidePrice,FactorDispatchMachine.factorPrice,DivisionMachine.sameWidth_price,
    TensorRemainderPairMachine.price,TensorRemainderMachine.price,physicalPrice]
  omega

theorem fixed_record_thirty_six (w : ℕ) :
    recordStepBound w .thirtySix≤physicalPrice w 0 1 :=
  fixed_record_two w

theorem physical_price_mono {w w' a a' p p' : ℕ}
    (hw : w≤w') (ha : a≤a') (hp : p≤p') : physicalPrice w a p≤physicalPrice w' a' p' := by
  simp only [physicalPrice]
  gcongr

theorem physical_price_diagonal (x : ℕ) :
    physicalPrice (x+1) (x+1) (x+1) ≤ 12000*(x+1)^5 := by
  simp only [physicalPrice]
  nlinarith only [Nat.zero_le x, Nat.zero_le (x^2), Nat.zero_le (x^3), Nat.zero_le (x^4),
    Nat.zero_le (x^5)]

theorem with_field_cap (w B : ℕ) (hB : 1≤B) (f : Factor)
    (hf : ∀ j, f=.paley j → 3^(2*j+1)≤B) :
    recordStepBound w f≤12000*(w+B+1)^5 := by
  have hi : w≤w+B+1 := by omega
  have hj : B≤w+B+1 := by omega
  have hm := physical_price_diagonal (w+B)
  cases f with
  | two =>
    exact (fixed_record_two w).trans
      ((physical_price_mono hi (Nat.zero_le _) (hB.trans hj)).trans hm)
  | thirtySix =>
    exact (fixed_record_thirty_six w).trans
      ((physical_price_mono hi (Nat.zero_le _) (hB.trans hj)).trans hm)
  | paley j =>
    have hp := hf j rfl
    have ha : 2*j+1≤B := (Nat.lt_pow_self (by decide : 1<3)).le.trans hp
    rw [paley_record_price]
    exact (physical_price_mono hi (ha.trans hj) (hp.trans hj)).trans hm

theorem list_with_field_cap (w B : ℕ) (hB : 1≤B) (fs : List Factor)
    (hf : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤B) :
    preparedStepBound w fs≤2+fs.length*(12000*(w+B+1)^5) := by
  induction fs with
  | nil => simp [preparedStepBound]
  | cons f fs ih =>
    have hhead := with_field_cap w B hB f (fun j e => hf j (e ▸ List.mem_cons_self))
    have htail := ih (fun j h => hf j (List.mem_cons_of_mem _ h))
    rw [prepared_step_bound_cons,List.length_cons,Nat.succ_mul]
    omega

def selectedStepBound (A R : ℕ) : ℕ :=
  2+inputLength R*(12000*(inputLength R+27*inputLength R^(A+1)+1)^5)

theorem selected_steps (A R : ℕ) (hR : 0<R) :
    preparedStepBound (inputLength R) (recipe A R)≤selectedStepBound A R := by
  let w := inputLength R
  let B := 27*w^(A+1)
  have hw : 0<w := by simp [w,inputLength]
  have hB : 1≤B := by
    have hp : 0<w^(A+1) := Nat.pow_pos hw
    change 1≤27*w^(A+1)
    omega
  have h := list_with_field_cap w B hB (recipe A R) (fun _ h => field_size_in_recipe A R h)
  have hf : (recipe A R).length≤w := (recipe_length A R hR).trans (by simp [w,inputLength])
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) 2)

theorem selected_source_sign_bounded (A R : ℕ) (hR : 4≤R) (i j : Fin (width (recipe A R))) :
    ∃ ticks≤selectedStepBound A R,
      Clocked (inputLength R) true (recipe A R) i.val j.val
        (oracle (recipe A R) i.val j.val) ticks := by
  have hp : 0<R := by omega
  have hw := (inputLength_bits hp).2
  have hF := (recipe_fits A R hp).trans_lt hw
  obtain ⟨n,hn,h⟩ := prepared_source_sign_bounded (w := inputLength R) (by omega) (recipe A R) hF i j
  have he := (selected_binary_budget A R hp i j).1
  exact ⟨n,hn.trans (selected_steps A R hp),by simpa only [he] using h⟩

end Patience.Orders.Query.TensorPreparedTrace
