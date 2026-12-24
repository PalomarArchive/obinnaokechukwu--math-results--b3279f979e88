module
public import Patience.OrdersRectanglePhysicalComplete
public import Patience.OrdersPreparedTensorPolynomial

/-! # Uniform polynomial majorant after the physical recipe has been prepared
Charges the actual word resize, numbered labels, tape fan-out, three normalized
read executions including all finite control and retired residues, and final
scoring. This is a bound for genuine existing physical charges, not the
older data-gate bill. The upstream raw recipe preparation is separate. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalSuffixBound

open Patience.Orders.Binary

theorem record_length (w : ℕ) (f : Factor) (suffix : List Factor) :
    (TensorStreamMachine.record f (bits (w+1) (width suffix))).length=
      (FactorDispatchMachine.degree f).length+w+4 := by
  simp [TensorStreamMachine.record,bits_length]
  omega

theorem degree_le (B : ℕ) (f : Factor)
    (hf : ∀ j, f=.paley j → 3^(2*j+1)≤B) : (FactorDispatchMachine.degree f).length≤B := by
  cases f with
  | two => exact Nat.zero_le _
  | thirtySix => exact Nat.zero_le _
  | paley j =>
    simpa only [FactorDispatchMachine.degree,List.length_replicate] using
      (Nat.lt_pow_self (by decide : 1<3)).le.trans (hf j rfl)

theorem prepared_length_le (w B : ℕ) (fs : List Factor)
    (h : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤B) :
    (TensorStreamMachine.prepared w fs).length≤fs.length*(B+w+4) := by
  induction fs with
  | nil => simp [TensorStreamMachine.prepared]
  | cons f fs ih =>
    have hd := degree_le B f (fun j e => h j (e ▸ List.mem_cons_self))
    have ht := ih (fun j e => h j (List.mem_cons_of_mem _ e))
    simp only [TensorStreamMachine.prepared,List.length_append,record_length,List.length_cons,Nat.succ_mul]
    omega

def suffixPrice (u w : ℕ) (fs : List Factor) : ℕ :=
  1+RecipeRawGeometryOperandsMachine.price u w+1+RecipeNumberedGeometryMachine.price u+1+
    RecipePreparedTypedGame.price u w fs

def postPolynomial (u w ell B : ℕ) : ℕ :=
  1+RecipeRawGeometryOperandsMachine.price u w+1+RecipeNumberedGeometryMachine.price u+1+
    RecipePreparedTypedGame.copyPrice u+RecipeTourTraceMachine.price u+1+
    (10*(ell*(B+w+4))+4)+1+
    (3*(RecipePreparedQueryLoadMachine.price u w+(2+ell*(12000*(w+B+1)^5))+1+2)+1)
    +1+RecipeTourTermScoreMachine.price u

theorem suffix_le (u w B ell : ℕ) (hB : 1≤B) (fs : List Factor)
    (hf : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤B) (hlen : fs.length≤ell) :
    suffixPrice u w fs≤postPolynomial u w ell B := by
  have ht := (prepared_length_le w B fs hf).trans (Nat.mul_le_mul_right _ hlen)
  have hs := (TensorPreparedTrace.list_with_field_cap w B hB fs hf).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 2)
  unfold suffixPrice postPolynomial RecipePreparedTypedGame.price RecipeTypedOracleTranscript.price
    RecipePreparedReadController.totalPrice RecipePreparedReadController.controllerPrice
    RecipePreparedSingleRead.price PreparedTapeCopiesMachine.price
  omega

theorem selected_suffix_le (A u w R : ℕ) (hR : 0<R) :
    suffixPrice u w (recipe A R)≤
      postPolynomial u w (inputLength R) (27*inputLength R^(A+1)) := by
  have hu : 0 < inputLength R := by simp [inputLength]
  have hB : 1≤27*inputLength R^(A+1) := by
    have hp := Nat.pow_pos (n:=A+1) hu
    omega
  exact suffix_le u w _ _ hB (recipe A R) (fun _ h => field_size_in_recipe A R h)
    ((recipe_length A R hR).trans (by simp [inputLength]))

theorem post_mono {u u' w w' ell ell' B B' : ℕ}
    (hu : u≤u') (hw : w≤w') (he : ell≤ell') (hb : B≤B') :
    postPolynomial u w ell B≤postPolynomial u' w' ell' B' := by
  unfold postPolynomial RecipeRawGeometryOperandsMachine.price RecipeNumberedGeometryMachine.price
    RecipePreparedTypedGame.copyPrice RecipeActionCopyMachine.price RecipeTourTraceMachine.price
    RecipePreparedQueryLoadMachine.price RecipeTourTermScoreMachine.price RecipeTourBodyScoreMachine.price
    RecipeSquareShapeMachine.price RecipeGeometryShapeCopies.price
    RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price
    RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price
  gcongr

theorem width_from_length (A R u : ℕ) (hR : 0<R) (hR' : R<2^u) :
    inputLength R≤u ∧ W (lastLevel A R+1) R≤96*(u^(A+1))^2+u+13 := by
  have hbits := (inputLength_bits hR).1
  have hlog : Nat.log 2 R<u := by
    by_contra nh
    have e : 2^u≤2^(Nat.log 2 R) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have h' : 2^(Nat.log 2 R)≤R := hbits
    omega
  have hu : inputLength R≤u := by unfold inputLength;omega
  have hl : lastLevel A R+1≤u^(A+1) :=
    (levels_poly_bits A R).trans (Nat.pow_le_pow_left hu _)
  refine ⟨hu,?_⟩
  unfold W
  gcongr

theorem selected_suffix_from_raw_width (A u R : ℕ) (hR : 0<R) (hR' : R<2^u) :
    suffixPrice u (W (lastLevel A R+1) R) (recipe A R)≤
      postPolynomial u (96*(u^(A+1))^2+u+13) u (27*u^(A+1)) := by
  obtain ⟨hu,hw⟩ := width_from_length A R u hR hR'
  exact (selected_suffix_le A u _ R hR).trans
    (post_mono le_rfl hw hu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)))

end Patience.Orders.Query.RectanglePhysicalSuffixBound
