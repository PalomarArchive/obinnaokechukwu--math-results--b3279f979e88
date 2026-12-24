module
public import Patience.OrdersBinaryPick

/-! # Charge all digit decisions of the actual greedy recipe
The measured pass computes the same factor list as the ordinary algorithm.
This counter covers all candidate products and cap comparisons. Constructing
the bases and reserves and manipulating the list are not part of the counter. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def decisionBudget (R : ℕ) := 12*(2*((inputLength R+12)*(15*(inputLength R+12)))+17*(inputLength R+12)+1)

def chooseFactors (R : ℕ) : ℕ → ℕ → ℕ → List Factor × ℕ
  | 0,_,_ => ([],0)
  | n+1,j,c =>
    let a := digit R c j (reserve (j+1) n)
    let z := chooseFactors R n (j+1) (c*exchange j a.1)
    (exchangeList j a.1 ++ z.1,a.2+z.2)

theorem reserve_pos (j n : ℕ) : 0<reserve j n := by
  unfold reserve; exact Finset.prod_pos (fun i _ => by unfold baseFactor; positivity)

theorem chooseFactors_spec (R n j c : ℕ) (hc : 0<c) (h : c*reserve j n≤R) :
    (chooseFactors R n j c).1=record R n j c ∧ (chooseFactors R n j c).2≤n*decisionBudget R := by
  induction n generalizing j c with
  | zero => simp [chooseFactors,record]
  | succ n ih =>
    let z := reserve (j+1) n
    let m := pick R c j z
    have h0 : c*baseFactor j^12*z≤R := by simpa [z,reserve_succ,←Nat.mul_assoc] using h
    have hf : c*exchange j m*z≤R := Nat.findGreatest_spec (P:=fun i => c*exchange j i*z≤R)
      (Nat.zero_le 12) (by simpa only [exchange_zero] using h0)
    have hp : 0<c*exchange j m := Nat.mul_pos hc (by unfold exchange baseFactor raisedFactor; positivity)
    obtain ⟨he,hcost⟩ := digit_spec hc (reserve_pos (j+1) n) h0
    change (digit R c j z).2≤decisionBudget R at hcost
    obtain ⟨hf',hz'⟩ := ih (j+1) (c*exchange j m) hp hf
    change (digit R c j z).1=m at he
    change (exchangeList j (digit R c j z).1 ++ (chooseFactors R n (j+1) (c*exchange j (digit R c j z).1)).1 =
      exchangeList j m ++ record R n (j+1) (c*exchange j m)) ∧
      (digit R c j z).2+(chooseFactors R n (j+1) (c*exchange j (digit R c j z).1)).2 ≤ (n+1)*decisionBudget R
    rw [he,hf',Nat.succ_mul]
    exact ⟨rfl,by omega⟩

def binaryRecipe (A R : ℕ) : List Factor × ℕ :=
  let n := depth A R
  let e := Nat.log 2 (R/stock n)
  let z := chooseFactors R n 0 (2^e)
  (List.replicate e Factor.two ++ z.1,z.2)

theorem binaryRecipe_spec (A R : ℕ) (hR : 0<R) :
    (binaryRecipe A R).1=recipe A R ∧ (binaryRecipe A R).2 ≤ inputLength R^(A+1)*decisionBudget R := by
  let n := depth A R; let B := stock n; let e := Nat.log 2 (R/B)
  have hB : 0<B := stock_pos _
  have hfit := depth_fits hR A
  have hp : R/B ≠ 0 := ne_of_gt ((Nat.le_div_iff_mul_le hB).mpr (by simpa [B,n] using hfit))
  have hlo : 2^e*B≤R := (Nat.le_div_iff_mul_le hB).mp (Nat.pow_log_le_self 2 hp)
  have hh : 2^e*reserve 0 n≤R := by simpa only [reserve_zero] using hlo
  obtain ⟨he,hb⟩ := chooseFactors_spec R n 0 (2^e) (by positivity) hh
  have hn : n≤lastLevel A R+1 := Nat.findGreatest_le _
  exact ⟨congrArg (List.replicate e Factor.two ++ ·) he,
    hb.trans (Nat.mul_le_mul_right _ (hn.trans (levels_poly_bits A R)))⟩

end Patience.Orders.Binary
