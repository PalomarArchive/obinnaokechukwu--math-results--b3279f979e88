module
public import Patience.OrdersRectanglePayoffHeadTM2

/-! # Literal rectangular source payoff and its fixed-width representation
Exact inverse-action geometry produces the same entry as the source
rectangular oracle. A finite result word represents the entire natural
result, not an overflowed truncation, even for quantum zero. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePayoffHeadTM2
open Patience.TourBorder Patience.TourOracle Patience.Orders.Binary

theorem large_rectPayoff {A m n rank q i j : ℕ} (hp : 0<rank)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let N := min m n
    let R := Query.cap (N-rank+1)
    let r := width (recipe A R)
    let p := RecipeNumberedGeometryMachine.pads N r
    let hfit : r*r+r+3≤N := (side_fits A (N-rank+1) (by omega)
      (RectangleRawPreparedTM2.cap_positive hL)).trans (by omega)
    let a := (actionIndex (r-1) p).symm
      ((⟨i,hi⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm)
    let b := (actionIndex (r-1) p).symm
      ((⟨j,hj⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm)
    rectPayoff A m n rank q i j=entry (oracle (recipe A R)) q a b := by
  intro N R r p hfit a b
  have hsize := RecipeNumberedGeometryMachine.exact_size (width_pos (recipe A R)) hfit
  have hi' : i<squareSize (r-1) p := hsize.symm ▸ hi
  have hj' : j<squareSize (r-1) p := hsize.symm ▸ hj
  have H := (numberedPayoff_correct A R q (r-1) p (RectangleRawPreparedTM2.cap_positive hL)
    ⟨i,hi'⟩ ⟨j,hj'⟩).1
  unfold rectPayoff
  rw [ite_eq_left hi,ite_eq_left hj]
  change (if 23≤N-rank+1 then
    if i' : i<squareSize (r-1) p then
      if j' : j<squareSize (r-1) p then (numberedPayoff A R q (r-1) p ⟨i,i'⟩ ⟨j,j'⟩).1 else 0
    else 0 else if i=j then q else 0)=_
  rw [ite_eq_left hL,dite_eq_left hi',dite_eq_left hj']
  exact H

private theorem main_le {k : ℕ} (B : Oracle) (q : ℕ) (x y : Fin (k+1) × Fin (k+1)) :
    mainEntry B q x y≤max 1 q := by
  unfold mainEntry
  split
  · split <;> omega
  · split
    · omega
    · split <;> omega

private theorem pin_le {k : ℕ} (B : Oracle) (q : ℕ) (x y : Pinned k) :
    pinEntry B q x y≤max 1 q := by
  rcases x with (a|a) <;> rcases y with (b|b)
  · exact main_le B q a b
  · simp only [pinEntry]; split <;> omega
  · simp only [pinEntry]; split <;> omega
  · exact Nat.zero_le _

private theorem padded_le {k p : ℕ} (B : Oracle) (q : ℕ) (x y : Padded k p) :
    paddedEntry B q x y≤max 1 q := by
  rcases x with (a|a) <;> rcases y with (b|b)
  · exact pin_le B q a b
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · unfold paddedEntry; split <;> omega

private theorem core_le {k p : ℕ} (B : Oracle) (q : ℕ) (x y : Aux (Padded k p)) :
    coreEntry B q x y≤max 1 q := by
  rcases x with (⟨⟩|(a|⟨⟩)) <;> rcases y with (⟨⟩|(b|⟨⟩))
  all_goals first
    | exact Nat.zero_le _
    | exact le_max_left _ _
    | exact padded_le B q a b
    | (simp only [coreEntry,bitNat];split <;> omega)

theorem entry_le {k p : ℕ} (B : Oracle) (q : ℕ) (x y : TourAction k p) :
    entry B q x y≤max 1 q := by
  unfold entry
  split
  · cases x <;> cases y
    all_goals first | exact Nat.zero_le _ | exact core_le B q _ _
  · exact (Nat.sub_le ..).trans (le_max_right _ _)

theorem rectPayoff_fits {A w m n rank q i j : ℕ} (hp : 0<rank) (hQ : q<2^w) (hW : 1<2^w) :
    rectPayoff A m n rank q i j<2^w := by
  by_cases hi : i<min m n
  · by_cases hj : j<min m n
    · by_cases hL : 23≤min m n-rank+1
      · rw [large_rectPayoff (A := A) (q := q) hp hi hj hL]
        exact (entry_le _ _ _ _).trans_lt (max_lt hW hQ)
      · simp only [rectPayoff,hi,hj,ite_true]
        rw [small_square _ _ _ _ _ _ (by omega)]
        split <;> omega
    · simp [rectPayoff,hi,hj,hQ]
  · simp [rectPayoff,hi,show 0<2^w by positivity]

end Patience.Orders.Query.RectanglePayoffHeadTM2
