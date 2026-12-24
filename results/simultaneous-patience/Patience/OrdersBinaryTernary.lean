module
public import Patience.OrdersBinaryTensor

/-! # Binary division drives the base-three address decoding
The inverse coefficient-word index uses little-endian digits. Repeated
division by three computes all of them with exactly a charged divisions. -/
@[expose] public section
namespace Patience.Orders.Query
open FieldSearch Binary

def digits3 (w : ℕ) : (a n : ℕ) → Word a × ℕ
  | 0,_ => (Fin.elim0,0)
  | a+1,n =>
    let qr := pairAddress w n 3
    let z := digits3 w a qr.1.1
    (Fin.cons (qr.1.2:K) z.1,qr.2+z.2)

theorem digits3_values {w : ℕ} (hw : 3<2^w) (a n : ℕ) (hn : n<2^w) :
    (∀ i : Fin a,((digits3 w a n).1 i).val=n/3^i.val%3) ∧
      (digits3 w a n).2=a*(w*(17*(w+1)+1)) := by
  induction a generalizing n with
  | zero => exact ⟨fun i => Fin.elim0 i,by simp [digits3]⟩
  | succ a ih =>
    have hqr := pairAddress_spec hn (by decide : 0<3) hw
    have ih' := ih (n/3) ((Nat.div_le_self _ _).trans_lt hn)
    simp only [digits3,hqr,ih'.2,Nat.succ_mul,add_comm,and_true]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ZMod.val_natCast]
    · simpa [pow_succ',←Nat.div_div_eq_div_mul] using ih'.1 j

theorem digits3_decode {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a)) (hx : x.val<2^w) :
    (digits3 w a x).1 = (wordIndex a).symm x := by
  funext i
  apply Fin.ext
  exact (digits3_values hw a x hx).1 i

def binaryDecode (w a : ℕ) (x : Fin (3^a+1)) : Option (Word a) × ℕ :=
  match finSuccEquiv _ x with
  | none => (none,0)
  | some z => let y := digits3 w a z; (some y.1,y.2)

theorem binaryDecode_spec {w a : ℕ} (hw : 3<2^w) (hQ : 3^a≤2^w) (x : Fin (3^a+1)) :
    (binaryDecode w a x).1=decodeWord a x ∧ (binaryDecode w a x).2≤a*(w*(17*(w+1)+1)) := by
  unfold binaryDecode decodeWord
  cases hx : finSuccEquiv (3^a) x with
  | none => simp [Equiv.trans_apply,hx]; rfl
  | some z =>
    have hz : z.val<2^w := z.isLt.trans_le hQ
    simp only [Equiv.trans_apply,hx,digits3_decode hw z hz,(digits3_values hw a z hz).2,le_refl,and_true]
    rfl

end Patience.Orders.Query
