module
public import Patience.OrdersBinaryField

/-! # Combined field and mixed-radix gate program for one selected sign
The same dataflow computes the value and the measured gates. The two fixed
base tables are treated as constant-size ROMs; their implementation and
software bookkeeping are not part of this gate count. -/
@[expose] public section
namespace Patience.Orders.Query
open FieldSearch Binary

def indexedFactor (w : ℕ) : (f : Factor) → Fin (size f) → Fin (size f) → Bool × ℕ
  | .two,x,y => (factorBit .two x y,0)
  | .thirtySix,x,y => (factorBit .thirtySix x y,0)
  | .paley j,x,y => fullPaley w j x y

def indexedAt (w : ℕ) (f : Factor) (i j : ℕ) :=
  if hi : i<size f then if hj : j<size f then indexedFactor w f ⟨i,hi⟩ ⟨j,hj⟩ else (true,0) else (true,0)

def allSign (w : ℕ) : List Factor → ℕ → ℕ → Bool × ℕ
  | [],_,_ => (true,0)
  | f::fs,i,j =>
    let s := width fs
    let u := pairAddress w i s; let v := pairAddress w j s
    let a := indexedAt w f u.1.1 v.1.1; let b := allSign w fs u.1.2 v.1.2
    (a.1==b.1,u.2+v.2+a.2+b.2+5)

def D (w : ℕ) := w*(17*(w+1)+1)
def Q (A R : ℕ) := 27*inputLength R^(A+1)
def B (w Q : ℕ) := 2*(Q*D w)+2000*(Q+1)^7+30*Q

theorem indexedFactor_spec (w T : ℕ) (hw : 3<2^w) (f : Factor) (hsize : size f<2^w)
    (hf : ∀ j, f=Factor.paley j → 3^(2*j+1)≤T) (i k : Fin (size f)) :
    (indexedFactor w f i k).1=factorBit f i k ∧ (indexedFactor w f i k).2≤B w T := by
  cases f with
  | two => exact ⟨rfl,Nat.zero_le _⟩
  | thirtySix => exact ⟨rfl,Nat.zero_le _⟩
  | paley j =>
    have ht := hf j rfl
    have ha : 2*j+1≤T := (Nat.lt_pow_self (by decide : 1<3)).le.trans ht
    have hg := field_gates_cap (2*j+1) T ht
    have hQ : 3^(2*j+1)≤2^w := by change 3^(2*j+1)+1<2^w at hsize; omega
    obtain ⟨he,hc⟩ := fullPaley_spec w j hw hQ i k
    refine ⟨he,hc.trans ?_⟩
    have hmul := Nat.mul_le_mul_right (D w) ha
    unfold B D at *
    omega

theorem allSign_spec (fs : List Factor) (w T : ℕ) (hw : 3<2^w) (hf : width fs<2^w)
    (hmax : ∀ j,Factor.paley j∈fs → 3^(2*j+1)≤T) (i j : Fin (width fs)) :
    (allSign w fs i j).1=tensor fs i j ∧ (allSign w fs i j).2≤fs.length*(2*D w+B w T+5) := by
  induction fs with
  | nil => simp [allSign,tensor]
  | cons f fs ih =>
    let e := (finProdFinEquiv (m:=size f) (n:=width fs)).symm
    have hs : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hf
    have hz : size f<2^w := (Nat.le_mul_of_pos_right _ (width_pos fs)).trans_lt hf
    have hi := pairAddress_spec (i.isLt.trans hf) (width_pos fs) hs
    have hj := pairAddress_spec (j.isLt.trans hf) (width_pos fs) hs
    obtain ⟨he,ha⟩ := indexedFactor_spec w T hw f hz (fun u h => hmax u (h ▸ List.mem_cons_self)) (e i).1 (e j).1
    obtain ⟨hc,hb⟩ := ih hs (fun u h => hmax u (List.mem_cons_of_mem _ h)) (e i).2 (e j).2
    have qi : i.val/width fs=(e i).1.val := rfl
    have qj : j.val/width fs=(e j).1.val := rfl
    have ri : i.val%width fs=(e i).2.val := rfl
    have rj : j.val%width fs=(e j).2.val := rfl
    simp only [allSign,hi,hj,qi,qj,ri,rj,indexedAt,(e i).1.isLt,(e j).1.isLt,dite_true,he,hc]
    refine ⟨rfl,?_⟩
    change D w+D w+(indexedFactor w f (e i).1 (e j).1).2+(allSign w fs (e i).2 (e j).2).2+5≤(fs.length+1)*(2*D w+B w T+5)
    rw [Nat.succ_mul fs.length (2*D w+B w T+5)]
    omega

def signBound (A R : ℕ) := Nat.log 2 R*(2*D (inputLength R)+B (inputLength R) (Q A R)+5)

theorem selected_sign (A R : ℕ) (hr : 4≤R) (i j : Fin (width (recipe A R))) :
    (allSign (inputLength R) (recipe A R) i j).1 = oracle (recipe A R) i j ∧
    (allSign (inputLength R) (recipe A R) i j).2 ≤ signBound A R := by
  have h0 : 0<R := by omega
  have hw := (inputLength_bits h0).2
  obtain ⟨he,hb⟩ := allSign_spec (recipe A R) (inputLength R) (Q A R) (by omega)
    ((recipe_fits A R h0).trans_lt hw) (fun u h => field_size_in_recipe A R h) i j
  exact ⟨he.trans (oracle_on _ _ _).symm,hb.trans (Nat.mul_le_mul_right _ (recipe_length A R h0))⟩

end Patience.Orders.Query
