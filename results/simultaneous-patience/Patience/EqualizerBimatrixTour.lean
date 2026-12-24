module
public import Patience.EqualizerBimatrixCost
public import Patience.EqualizerTourExplicit
/-! # A concrete family of nonconstant binary bimatrix games -/
open Matrix
open scoped BigOperators Matrix
namespace Patience.Bimatrix
open Patience.TourBorder

public theorem tour_bimatrix {k : ℕ} (hk : 3≤k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ*H=((k+1:ℕ):ℝ) • 1)
    (hc : ∀ i, H i 0=1) (hr : ∀ j,H 0 j=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1) (p : ℕ) :
    ∃ (A B : Matrix (Act (TourAction k p)) (Act (TourAction k p)) ℝ)
      (x y : Act (TourAction k p) → ℝ),
      IsPayoffGrid 1 A ∧ IsPayoffGrid 1 B ∧
      (∃ i j i' j', (A+B) i j ≠ (A+B) i' j') ∧
      (∀ α β : ℝ, 0<α → 0<β → ¬∃ r c : Act (TourAction k p) → ℝ,
        ∀ i j, α*A i j+β*B i j=r i+c j) ∧
      (∀ z w, Nash A B z w ↔ z=x ∧ w=y) ∧
      (∀ i, 0<x i) ∧ (∀ i, 0<y i) ∧
      (((k+1:ℕ):ℝ)/2)^((k+1)*k-1) ≤ min (rankCost x 1) (rankCost y 1) := by
  let G := game 1 (Tour.padded H hg 1 p) (leftBits k p) (rightBits (by omega : 2≤k) H p)
  obtain ⟨hgrid,z,w,L,hL,out⟩ := tour_game hk H hg hc hr hs 1 p (by decide)
  simp only [Nat.cast_one] at hgrid out
  have hk' : 4 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 4≤k+1)
  have he : 0 < (k+1)*k-1 := by nlinarith [Nat.sub_add_cancel (by nlinarith : 1≤(k+1)*k)]
  have hL' : 1<L := (one_lt_pow₀ (by linarith : 1<((k+1:ℕ):ℝ)/2) he.ne').trans_le (by simpa using hL)
  let v := (1+L⁻¹)/2
  have hv : 0<v := by dsimp [v]; positivity
  have hv' : v<1 := by dsimp [v]; linarith [inv_lt_one_of_one_lt₀ hL']
  have val : 2*v-1=L⁻¹ := by dsimp [v]; ring
  have saddle : SaddleAt G z w v := (out.uniqueSaddle z w v).mpr ⟨rfl,rfl,val⟩
  have hpos := inv_pos.mpr out.positiveMass
  have hh := transfer_binary G hgrid saddle hv hv' (fun i => hpos.trans_le (out.rowMin i))
    (fun i => hpos.trans_le (out.colMin i)) (fun x y h =>
      let he := (out.uniqueSaddle x y v).mp h; ⟨he.1,he.2.1⟩)
  obtain ⟨A,ha⟩ := out.rowUnits
  obtain ⟨B,hb⟩ := out.colUnits
  have rx : rankCost z 1=L := by
    rw [rankCost,rankProb_one_eq_of_min z hpos ⟨A 0,ha 0⟩ (fun i _ => out.rowMin i),inv_inv]
  have ry : rankCost w 1=L := by
    rw [rankCost,rankProb_one_eq_of_min w hpos ⟨B 0,hb 0⟩ (fun i _ => out.colMin i),inv_inv]
  obtain ⟨rg,cg,eqn,xp,yp,cost⟩ := hh
  have bd := cost 0 Fintype.card_pos
  rw [Nat.zero_add,rx,ry] at bd
  exact ⟨rowPay G,colPay G,rowStrat z v,colStrat w v,rg,cg,
    ⟨_,_,_,_,total_nonconstant G⟩,not_rescalable G,eqn,xp,yp,
    (show (((k+1:ℕ):ℝ)/2)^((k+1)*k-1) ≤ L by simpa using hL).trans (le_min bd.1 bd.2)⟩

end Patience.Bimatrix
