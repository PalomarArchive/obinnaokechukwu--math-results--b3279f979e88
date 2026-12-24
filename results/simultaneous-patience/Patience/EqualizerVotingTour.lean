module
public import Patience.EqualizerVotingTransfer
public import Patience.EqualizerTourExplicit
import Mathlib.Data.Int.Order.Units

/-! # Actual reciprocal voting rules from the Euler construction -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
open Patience.Conversion Patience.TourBorder Patience.Tour

/-- Unimodular binary real grids admit an integral unimodular lift with
exactly those entries, including the two auxiliary blocks. -/
public theorem lift_unit_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hg : IsPayoffGrid 1 B) (hd : |B.det|=1) :
    ∃ C : Matrix ι ι ℤ, IsUnit C ∧ realMatrix C=B := by
  choose t _ ht using hg
  let C : Matrix ι ι ℤ := Matrix.of fun i j => ((t i j):ℤ)
  have he : realMatrix C=B := by
    ext i j; simpa [realMatrix,C] using (ht i j).symm
  rw [←he] at hd
  change |(C.map (fun z : ℤ => (z:ℝ))).det|=1 at hd
  rw [← Int.cast_det] at hd
  exact ⟨C,(isUnit_iff_isUnit_det _).mpr (Int.isUnit_iff_abs_eq.mpr (by exact_mod_cast hd)),he⟩

/-- Every Euler order, including every padding size, supplies two actual
monotone self-dual all-pivotal rules with a unique minimum-sum integral
representation. Their totals agree and retain the full amplification. -/
public theorem tour_voting {k : ℕ} (hk : 3 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
    (hc : ∀ i, H i 0=1) (hr : ∀ i, H 0 i=1) (hs : ∀ i j, H i j=1 ∨ H i j= -1)
    (p : ℕ) : ∃ X Y : TourAction k p → ℤ, Certified X ∧ Certified Y ∧
      (∑ i,X i)=(∑ i,Y i) ∧ ((((k+1:ℕ):ℝ)/2)^((k+1)*k-1)) ≤ ((∑ i,X i):ℝ) := by
  let A := padded H hg (1:ℝ) p
  let w := leftBits k p
  let b := rightBits (by omega : 2≤k) H p
  let B := core A w b
  have ag : IsPayoffGrid 1 A := by
    intro i j; obtain ⟨n,hn⟩ := padded_grid H hg hc hs 1 (by decide) p i j
    exact ⟨n,by omega,by simpa [A] using hn⟩
  have bg : IsPayoffGrid 1 B := core_grid 1 (by decide) A w b ag
  have bd : |B.det|=1 := by simpa [B,core,conversionCore,A] using padded_det_abs H hg hc 1 p
  obtain ⟨C,hu,he⟩ := lift_unit_grid B bg bd
  obtain ⟨_,x,y,L,hbound,out⟩ := tour_game hk H hg hc hr hs 1 p (by decide)
  simp only [Nat.cast_one,one_mul] at hbound out
  let v := (1+L⁻¹)/2
  have hb : 2*v-1=L⁻¹ := by dsimp [v]; ring
  have hsa := (out.uniqueSaddle x y v).mpr ⟨rfl,rfl,hb⟩
  change SaddleAt (shiftPayoff 1 (signedBorder 1 1 (selector w) (selector b) B)) x y v at hsa
  rw [←he] at hsa bg
  obtain ⟨X,Y,hX,hY,sX,sY,_⟩ := votes_of_game C hu bg 1 (by decide) (selector w) (selector b)
    x y v L out.positiveMass hb (fun i => (inv_pos.mpr out.positiveMass).trans_le (out.rowMin i))
    (fun i => (inv_pos.mpr out.positiveMass).trans_le (out.colMin i)) (by simpa using hsa)
  exact ⟨X,Y,hX,hY,by exact_mod_cast sX.trans sY.symm,hbound.trans_eq sX.symm⟩

end Patience.Voting
