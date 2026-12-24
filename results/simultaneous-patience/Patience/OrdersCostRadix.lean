module
public import Patience.OrdersCostWidth

/-! # Read a selected Hadamard sign using only its prepared suffix widths
The proofs carried alongside the widths and the finite coordinates are
erased. No comparison against an uncomputed power and no recursive width
recalculation is needed to decode the next factor. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary


/-- One numerical division, with a proof that its two outputs are valid
tensor coordinates when the incoming digit is in range. -/
def radixAddress (w s : ℕ) (f : Factor) (fs : List Factor)
    (hs : s=width fs) (hw : width (f::fs)<2^w) (i : Fin (width (f::fs))) :
    (Fin (size f) × Fin (width fs)) × ℕ :=
  let u := pairAddress w i s
  have hl : s<2^w := hs ▸ (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hw
  have h0 : 0<s := hs ▸ width_pos fs
  have hu := pairAddress_spec (i.isLt.trans hw) h0 hl
  let ij := (finProdFinEquiv (m:=size f) (n:=width fs)).symm i
  have e1 : u.1.1=ij.1.val := by dsimp only [u]; rw [hu,hs]; rfl
  have e2 : u.1.2=ij.2.val := by dsimp only [u]; rw [hu,hs]; rfl
  ((⟨u.1.1,e1 ▸ ij.1.isLt⟩,⟨u.1.2,e2 ▸ ij.2.isLt⟩),u.2)

theorem radixAddress_spec (w s : ℕ) (f : Factor) (fs : List Factor)
    (hs : s=width fs) (hw : width (f::fs)<2^w) (i : Fin (width (f::fs))) :
    radixAddress w s f fs hs hw i=((finProdFinEquiv (m:=size f) (n:=width fs)).symm i,D w) := by
  subst s
  have h := pairAddress_spec (i.isLt.trans hw) (width_pos fs)
    ((Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hw)
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun x : (ℕ×ℕ)×ℕ => x.1.1) h
    · apply Fin.ext
      exact congrArg (fun x : (ℕ×ℕ)×ℕ => x.1.2) h
  · change (pairAddress w i (width fs)).2=D w
    exact congrArg Prod.snd h

def radixSign (w : ℕ) : (fs : List Factor) → (rs : List (Factor×ℕ×ℕ)) →
    rs=radices fs → width fs<2^w → Fin (width fs) → Fin (width fs) → Bool × ℕ
  | [],_,_,_,_,_ => (true,0)
  | f::fs,rs,h,hw,i,j =>
    let s := (rs.headD (f,0,0)).2.2
    have hs : s=width fs := by simp [s,h,radices]
    have ht : rs.tail=radices fs := by simp [h,radices]
    have hw' := (Nat.le_mul_of_pos_left (width fs) (size_pos f)).trans_lt hw
    let u := radixAddress w s f fs hs hw i
    let v := radixAddress w s f fs hs hw j
    let a := indexedFactor w f u.1.1 v.1.1
    let b := radixSign w fs rs.tail ht hw' u.1.2 v.1.2
    (a.1==b.1,u.2+v.2+a.2+b.2+5)

theorem radixSign_spec (w T : ℕ) (hw : 3<2^w) (fs : List Factor)
    (rs : List (Factor×ℕ×ℕ)) (hrs : rs=radices fs) (hf : width fs<2^w)
    (hmax : ∀ j,Factor.paley j∈fs → 3^(2*j+1)≤T) (i j : Fin (width fs)) :
    (radixSign w fs rs hrs hf i j).1=tensor fs i j ∧
    (radixSign w fs rs hrs hf i j).2≤fs.length*(2*D w+B w T+5) := by
  induction fs generalizing rs with
  | nil => simp [radixSign,tensor]
  | cons f fs ih =>
    subst rs
    let e := (finProdFinEquiv (m:=size f) (n:=width fs)).symm
    have ht : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hf
    have hsz : size f<2^w := (Nat.le_mul_of_pos_right _ (width_pos fs)).trans_lt hf
    obtain ⟨he,hc⟩ := indexedFactor_spec w T hw f hsz
      (fun u h => hmax u (h ▸ List.mem_cons_self)) (e i).1 (e j).1
    obtain ⟨hh,hb⟩ := ih (radices fs) rfl ht (fun u h => hmax u (List.mem_cons_of_mem _ h)) (e i).2 (e j).2
    unfold radixSign
    simp only [radices,List.headD_cons,List.tail_cons,radixAddress_spec,show
      (finProdFinEquiv (m:=size f) (n:=width fs)).symm=e from rfl,he,hh,tensor,true_and,List.length_cons]
    rw [Nat.succ_mul fs.length (2*D w+B w T+5)]
    omega

end Patience.Orders.Query
