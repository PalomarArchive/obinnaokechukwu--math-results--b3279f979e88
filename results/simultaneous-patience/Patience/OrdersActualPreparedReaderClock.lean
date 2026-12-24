module
public import Patience.OrdersPreparedReaderListClock
public import Patience.OrdersPreparedTensorReadTM2

/-! # Actual selected standard prepared-reader clock
The literal reader price includes parsing, radix division and physical
routing, the exact fixed or Paley factor evaluation with all scratch
retirement, and the genuine numeric rearm. The whole source list
traversal is bounded in the raw binary fit width, for every fixed A. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedReaderPolynomial
open Patience.Orders.Binary FieldSearch

def evalClock (A u : ℕ) : ℕ :=
  2*paddedWidth A u+6+6*cardinal A u+10+2*decodeClock A u+fieldClock A u

def answerClock (A u : ℕ) : ℕ :=
  evalClock A u+1+172*(paddedWidth A u+cardinal A u+4*evalClock A u+1)

def fullHeadClock (A u : ℕ) : ℕ :=
  headClock A u+answerClock A u+17*paddedWidth A u+22+4

def readClock (A u : ℕ) : ℕ := u*fullHeadClock A u+3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem factor_inventory_bound : FactorAnswerCleanTM2.inventory.length≤172 := by
  have h : Fintype.card FactorAnswerCleanTM2.Bank=172 := by decide
  unfold FactorAnswerCleanTM2.inventory
  rw [Finset.length_toList,←h]
  exact Finset.card_le_univ _

theorem factor_eval_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    FactorAnswerCleanTM2.evalPrice (W (lastLevel A R+1) R) f≤evalClock A u := by
  have hu : 0<u := by
    by_contra h
    have hzero : u=0 := by omega
    subst u
    simp only [pow_zero] at hfit
    omega
  have hw := (width_and_count (A:=A) hR hfit).1
  cases f with
  | two => unfold FactorAnswerCleanTM2.evalPrice evalClock; dsimp only; omega
  | thirtySix => unfold FactorAnswerCleanTM2.evalPrice evalClock; dsimp only; omega
  | paley j =>
    have ha : 2*j+1≤cardinal A u :=
      FullFieldMachine.cardinal_degree_le (recipe_field_cardinal_width A R u hu hfit hf)
    have hd := decode_price hu hfit (hw.trans (Nat.le_succ _)) hf
    have hc : FullFieldCleanTM2.price (2*j+1)≤fieldClock A u :=
      recipe_field_clean_clock A R u hu hfit hf
    unfold FactorAnswerCleanTM2.evalPrice FactorEvalTM2.paleyPrice evalClock
    dsimp only
    omega

theorem factor_answer_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    FactorAnswerCleanTM2.price (W (lastLevel A R+1) R) f≤answerClock A u := by
  have hu : 0<u := by
    by_contra h
    have hzero : u=0 := by omega
    subst u
    simp only [pow_zero] at hfit
    omega
  have hw := (width_and_count (A:=A) hR hfit).1
  have hd := factor_degree hu hfit hf
  have he := factor_eval_price hR hfit hf
  have hm : max (W (lastLevel A R+1) R) (FactorDispatchMachine.degree f).length≤
      paddedWidth A u+cardinal A u := by omega
  unfold FactorAnswerCleanTM2.price answerClock
  gcongr
  exact factor_inventory_bound

theorem actual_head_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    PreparedTensorReadTM2.headPrice (W (lastLevel A R+1) R) f≤fullHeadClock A u := by
  have hw := (width_and_count (A:=A) hR hfit).1
  have hh := head_price hR hfit hf
  have ha := factor_answer_price hR hfit hf
  unfold PreparedTensorReadTM2.headPrice fullHeadClock TensorNumericRearmTM2.price
  omega

theorem actual_read_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u) :
    PreparedTensorReadTM2.readPrice (W (lastLevel A R+1) R) (recipe A R)≤readClock A u := by
  unfold PreparedTensorReadTM2.readPrice readClock
  exact Nat.add_le_add_right (selected_sum_le hR hfit _ _ (fun _ hf=>actual_head_price hR hfit hf)) _

end Patience.Orders.Query.PreparedReaderPolynomial
