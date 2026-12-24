module
public import Patience.OrdersBinaryDepth

/-! # Fully charged arithmetic of each greedy level
The suffix reserve, every trial exchange factor, both candidate products,
the cap comparison and the accepted prefix update are computed here by
the verified bit circuits. Only factor-list bookkeeping remains outside. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def exchangeBudget (L R : ℕ) := (4*L+21)*Positive.opPrice (W L R)
def cmpBudget (L R : ℕ) := let w := W L R; 2*(w*(15*w))+17*w+1

def trialPrepared (L R c j z m : ℕ) : Bool × ℕ :=
  let a := Positive.run (W L R) (exchangeCode j m)
  let b := trial (W L R) R c a.1 z
  (b.1,a.2+b.2)

theorem exchangeRun_spec (L R j m : ℕ) (hj : j+1≤L) (hm : m≤12) :
    let a := Positive.run (W L R) (exchangeCode j m)
    a.1=exchange j m ∧ a.2≤exchangeBudget L R := by
  obtain ⟨hv,hc⟩ := Positive.run_spec _ _ (exchangeWidth j m L R hj hm)
  rw [exchangeCode_ops j m hm] at hc
  exact ⟨hv.trans (exchangeCode_val _ _),hc.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem trialPrepared_spec (L R c j z m : ℕ) (hc : 0<c) (hz : 0<z) (hj : j+1≤L)
    (hm : m≤12) (hfit : c*baseFactor j^12*z≤R) :
    (trialPrepared L R c j z m).1=decide (c*exchange j m*z≤R) ∧
      (trialPrepared L R c j z m).2≤exchangeBudget L R+cmpBudget L R := by
  obtain ⟨he,hb⟩ := exchangeRun_spec L R j m hj hm
  have hp : 0<exchange j m := by unfold exchange baseFactor raisedFactor; positivity
  have hcand := (candidate_width hfit m hm).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show inputLength R+12≤W L R by unfold W; omega))
  simp only [trialPrepared,he,trial_spec (capWidth L R) hc hp hz hcand,true_and]
  exact Nat.add_le_add_right hb _

def layerBudget (L R : ℕ) := L*(2*L+18)*Positive.opPrice (W L R) +
  12*(exchangeBudget L R+cmpBudget L R)+exchangeBudget L R+(W L R)*(15*W L R)

def getFactors (L R : ℕ) : ℕ → ℕ → ℕ → List Factor × ℕ
  | 0,_,_ => ([],0)
  | n+1,j,c =>
    let s := Positive.run (W L R) (reserveCode (j+1) n)
    let m := chooseDigit (trialPrepared L R c j s.1) 12
    let e := Positive.run (W L R) (exchangeCode j m.1)
    let v := mulW (W L R) c e.1
    let t := getFactors L R n (j+1) v.1
    (exchangeList j m.1++t.1,s.2+m.2+e.2+v.2+t.2)

theorem getFactors_spec (L R n j c : ℕ) (hc : 0<c) (hn : j+n≤L) (hfit : c*reserve j n≤R) :
    (getFactors L R n j c).1=record R n j c ∧ (getFactors L R n j c).2≤n*layerBudget L R := by
  induction n generalizing j c with
  | zero => simp [getFactors,record]
  | succ n ih =>
    let z := reserve (j+1) n
    let m := pick R c j z
    have hL : j+1+n≤L := by omega
    have h0 : c*baseFactor j^12*z≤R := by simpa [z,reserve_succ,←Nat.mul_assoc] using hfit
    have hz : 0<z := reserve_pos _ _
    obtain ⟨hs,hsc⟩ := generatedReserve (j+1) n L R hL
    obtain ⟨hm,hmc⟩ := chooseDigit_spec (trialPrepared L R c j z)
      (fun i => c*exchange j i*z≤R) 12 _ (fun i hi => trialPrepared_spec L R c j z i hc hz (by omega) hi h0)
    change (chooseDigit (trialPrepared L R c j z) 12).1=m at hm
    have hmd : m≤12 := Nat.findGreatest_le _
    obtain ⟨hx,hxc⟩ := exchangeRun_spec L R j m (by omega) hmd
    have hf : c*exchange j m*z≤R := Nat.findGreatest_spec (P:=fun i => c*exchange j i*z≤R)
      (Nat.zero_le 12) (by simpa only [exchange_zero] using h0)
    have he : 0<exchange j m := by unfold exchange baseFactor raisedFactor; positivity
    have hb := ((Nat.le_mul_of_pos_right _ hz).trans hf).trans_lt (capWidth L R)
    have hd := mulW_spec ((Nat.le_mul_of_pos_right _ he).trans_lt hb) ((Nat.le_mul_of_pos_left _ hc).trans_lt hb) hb
    obtain ⟨ht,htc⟩ := ih (j+1) (c*exchange j m) (Nat.mul_pos hc he) hL hf
    have hsc' := hsc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2*L+18) (show n≤L by omega)))
    change (Positive.run (W L R) (reserveCode (j+1) n)).1=z at hs
    simp only [getFactors,record,hs,hm,hx,hd,ht]
    refine ⟨rfl,?_⟩
    rw [Nat.succ_mul n (layerBudget L R)]
    calc
      _ ≤ layerBudget L R+n*layerBudget L R :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hsc' hmc) hxc) _) htc
      _ = _ := Nat.add_comm ..

end Patience.Orders.Binary
