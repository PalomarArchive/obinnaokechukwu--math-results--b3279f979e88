module
public import Patience.OrdersBinaryStock

/-! # Every stock trial, including oversized candidates, is charged
This is the bounded longest-fitting-prefix scan. Its trial inputs have
at most 96L² + bitLength(R) + 13 wires, whether or not they fit in R. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def W (L R : ℕ) := 96*L^2+inputLength R+13

theorem stockWidth (L R : ℕ) : 96*L^2+1≤W L R := by unfold W; omega
theorem capWidth (L R : ℕ) : R<2^(W L R) :=
  (Nat.lt_pow_succ_log_self (by decide : 1<2) R).trans_le (Nat.pow_le_pow_right (by decide) (by unfold W inputLength; omega))

theorem generatedReserve (j n L R : ℕ) (h : j+n≤L) :
    let w := W L R
    (Positive.run w (reserveCode j n)).1=reserve j n ∧
      (Positive.run w (reserveCode j n)).2≤n*(2*L+18)*Positive.opPrice w := by
  intro w
  obtain ⟨hv,hc⟩ := Positive.run_spec w (reserveCode j n)
    ((reserveCode_width j n L h).trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R)))
  exact ⟨hv.trans (reserveCode_val _ _),hc.trans (Nat.mul_le_mul_right _ ((reserveCode_ops j n).trans (by gcongr)))⟩

theorem exchangeWidth (j m L R : ℕ) (hj : j+1≤L) (hm : m≤12) : (exchangeCode j m).val<2^(W L R) := by
  have hh : baseFactor j^12≤stock (j+1) := by
    rw [stock,Finset.prod_range_succ]
    apply Nat.le_mul_of_pos_left
    exact stock_pos j
  have hb := hh.trans (stock_le_power _)
  have hle : 96*(j+1)^2≤96*L^2 := by gcongr
  have hi := (exchange_le j m hm).trans (Nat.mul_le_mul_left 4096 (hb.trans (Nat.pow_le_pow_right (by decide) hle)))
  have he : (4096:ℕ)*2^(96*L^2)=2^(96*L^2+12) := by rw [pow_add]; omega
  rw [he] at hi
  exact hi.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold W; omega))

def testStock (L R n : ℕ) : Bool × ℕ :=
  let w := W L R
  let s := Positive.run w (reserveCode 0 n)
  let b := conditional w R s.1
  (b.1.2,s.2+b.2)

def stockBudget (L R : ℕ) := L*(2*L+18)*Positive.opPrice (W L R)+17*W L R+1

theorem testStock_spec (L R n : ℕ) (hn : n≤L) :
    (testStock L R n).1=decide (stock n≤R) ∧ (testStock L R n).2≤stockBudget L R := by
  obtain ⟨he,hc⟩ := generatedReserve 0 n L R (by omega)
  have h := reserveCode_width 0 n L (by omega)
  rw [reserveCode_val,reserve_zero] at h
  rw [reserve_zero] at he
  have hh := h.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  simp only [testStock,he,conditional_spec (capWidth L R) hh,true_and]
  unfold stockBudget
  apply (Nat.add_le_add_right hc _).trans
  have hn' := Nat.mul_le_mul_right (Positive.opPrice (W L R)) (Nat.mul_le_mul_right (2*L+18) hn)
  omega

def plannedDepth (A R : ℕ) := let L := lastLevel A R+1; chooseDigit (testStock L R) L

theorem plannedDepth_spec (A R : ℕ) :
    (plannedDepth A R).1=depth A R ∧
    (plannedDepth A R).2≤(lastLevel A R+1)*stockBudget (lastLevel A R+1) R :=
  chooseDigit_spec _ _ _ _ (fun n hn => testStock_spec _ _ n hn)

end Patience.Orders.Binary
