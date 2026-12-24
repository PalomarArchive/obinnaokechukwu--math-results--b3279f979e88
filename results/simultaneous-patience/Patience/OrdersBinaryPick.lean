module
public import Patience.OrdersBinaryMultiply

/-! # Real bit work of the greedy digit comparisons
A candidate is formed by two gate-level schoolbook products, then compared
against the input cap by the binary subtractor. This is plugged into the
same descending digit scan as the greedy order-selection code. -/
@[expose] public section
namespace Patience.Orders.Binary

def mulW (w a b : ℕ) := product w b (bits w a)

theorem mulW_spec {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) (hab : a*b<2^w) :
    mulW w a b=(a*b,w*(15*w)) := by
  rw [mulW,product_spec _ _ hb _ (by simpa [value_bits ha] using hab),value_bits ha,bits_length]

def trial (w R c e z : ℕ) : Bool × ℕ :=
  let a := mulW w c e; let b := mulW w a.1 z
  let t := conditional w R b.1
  (t.1.2,a.2+b.2+t.2)

theorem trial_spec {w R c e z : ℕ} (hR : R<2^w) (hc : 0<c) (he : 0<e) (hz : 0<z)
    (h : c*e*z<2^w) :
    trial w R c e z=(decide (c*e*z≤R),2*(w*(15*w))+17*w+1) := by
  have ha : c*e<2^w := (Nat.le_mul_of_pos_right _ hz).trans_lt h
  have hc' : c<2^w := (Nat.le_mul_of_pos_right _ he).trans_lt ha
  have he' : e<2^w := (Nat.le_mul_of_pos_left _ hc).trans_lt ha
  have hz' : z<2^w := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc he)).trans_lt h
  simp only [trial,mulW_spec hc' he' ha,mulW_spec ha hz' h,conditional_spec hR h]
  congr 1; ring

def chooseDigit (f : ℕ → Bool × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | m+1 =>
    let z := f (m+1)
    if z.1 then (m+1,z.2) else let t := chooseDigit f m; (t.1,z.2+t.2)

theorem chooseDigit_spec (f : ℕ → Bool × ℕ) (P : ℕ→Prop) [DecidablePred P] (m b : ℕ)
    (h : ∀ i≤m,(f i).1=decide (P i) ∧ (f i).2≤b) :
    (chooseDigit f m).1=Nat.findGreatest P m ∧ (chooseDigit f m).2≤m*b := by
  induction m with
  | zero => simp [chooseDigit]
  | succ m ih =>
    have hh := h (m+1) (le_refl _)
    have ht := ih (fun i hi => h i (by omega))
    by_cases he : P (m+1) <;> simp [chooseDigit,hh.1,he,ht.1,Nat.succ_mul] <;> omega

def digit (R c j z : ℕ) := chooseDigit (fun m => trial (inputLength R+12) R c (exchange j m) z) 12

theorem digit_spec {R c j z : ℕ} (hc : 0<c) (hz : 0<z) (hfit : c*baseFactor j^12*z≤R) :
    (digit R c j z).1=pick R c j z ∧ (digit R c j z).2 ≤
       12*(2*((inputLength R+12)*(15*(inputLength R+12)))+17*(inputLength R+12)+1) := by
  let w := inputLength R+12
  have hR : R<2^w := (Nat.lt_pow_succ_log_self (by decide : 1<2) R).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [w,inputLength]; omega))
  apply chooseDigit_spec _ (fun m => c*exchange j m*z≤R) _ _
  intro i hi
  have he : 0<exchange j i := by unfold exchange baseFactor raisedFactor; positivity
  rw [trial_spec hR hc he hz (candidate_width hfit i hi)]
  exact ⟨rfl,le_refl _⟩

end Patience.Orders.Binary
