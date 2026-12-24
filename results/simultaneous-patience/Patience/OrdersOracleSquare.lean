module
public import Patience.OrdersOracleIndex

/-! # A natural-number query interface for the prescribed-rank square game
The caller supplies only A,N,rank,q and two natural addresses. When the
tour cannot fit, the fallback is q times the identity, as in the paper. -/
@[expose] public section
namespace Patience.Orders.Query
open Matrix TourBorder TourOracle

theorem exchange_four (j m : ℕ) : 4≤exchange j m := by
  have hb : 4≤baseFactor j := by unfold baseFactor; omega
  have hr : 4≤raisedFactor j := by unfold raisedFactor; omega
  have hz : 1≤baseFactor j ^ (12-m) := Nat.one_le_pow _ _ (by omega)
  have ht : 1≤raisedFactor j ^ m := Nat.one_le_pow _ _ (by omega)
  by_cases hm : m=0
  · subst m
    have := Nat.pow_le_pow_right (by omega : 0<baseFactor j) (show 1≤12 by decide)
    simp [exchange] at this ⊢; omega
  · have hl : 1≤m := by omega
    have hh : raisedFactor j≤raisedFactor j ^m := by simpa using Nat.pow_le_pow_right (by omega : 0<raisedFactor j) hl
    exact (hr.trans hh).trans (by simpa only [exchange,one_mul] using Nat.mul_le_mul_right (raisedFactor j^m) hz)

theorem recipe_four (A R : ℕ) (hR : 4≤R) : 4≤width (recipe A R) := by
  cases h : depth A R with
  | zero =>
    have hl : 2≤Nat.log 2 R := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hR
    simpa [recipe,h,recipeAt,record,stock,width_twos] using (Nat.pow_le_pow_right (by decide : 0<2) hl)
  | succ n =>
    change 4≤width (recipeAt R (depth A R))
    rw [h,recipeAt,width_append,record,width_append,width_exchange]
    let a := 2^Nat.log 2 (R/stock (n+1))
    let m := pick R a 0 (reserve (0+1) n)
    let f := width (List.replicate (Nat.log 2 (R/stock (n+1))) Factor.two)
    let z := width (record R n 1 (a*exchange 0 m))
    change 4≤f*(exchange 0 m*z)
    have h1 : 1≤f := width_pos _
    have h2 : 1≤z := width_pos _
    simpa only [one_mul,mul_one] using Nat.mul_le_mul h1 (Nat.mul_le_mul (exchange_four 0 m) h2)

def squarePayoff (A N rank q i j : ℕ) : ℕ :=
  let T := N-rank+1
  if 23≤T then
    let R := cap T
    let r := side A T
    let p := padding N r
    if hi : i<squareSize (r-1) p then
      if hj : j<squareSize (r-1) p then (numberedPayoff A R q (r-1) p ⟨i,hi⟩ ⟨j,hj⟩).1
      else 0
    else 0
  else if i=j then q else 0

theorem small_square (A N rank q i j : ℕ) (h : N-rank+1<23) :
    squarePayoff A N rank q i j=(if i=j then q else 0) := by simp [squarePayoff,show ¬23≤N-rank+1 by omega]

theorem large_square {N rank : ℕ} (A q : ℕ) (hrank : 0<rank) (hT : 23≤N-rank+1) (hq : 0<q)
    :
    let T := N-rank+1
    let R := cap T
    let r := side A T
    let p := padding N r
    ∃ (hk : 2≤r-1) (hg : (asTable (r-1) (oracle (recipe A R)))ᵀ * asTable (r-1) (oracle (recipe A R))=((r-1+1:ℕ):ℝ) • 1)
      (e : TourAction (r-1) p ≃ Fin N), ∀ i j : Fin N,
      game q (Tour.padded (asTable _ (oracle (recipe A R))) hg q p) (leftBits (r-1) p)
        (rightBits hk (asTable _ (oracle (recipe A R))) p) (e.symm i) (e.symm j)=
        (squarePayoff A N rank q i j:ℝ) := by
  intro T R r p
  have hcap : 4≤R := (le_cap_iff (by omega : 3≤T)).mpr hT
  have hside : 4≤r := recipe_four A R hcap
  have hw : width (recipe A R)=r-1+1 := by change r=r-1+1; omega
  have hfit : T≤N := by dsimp [T]; omega
  have hd := exact_dimension A (show 4≤T by omega) (show 0<R by omega) hfit
  let e := (actionIndex (r-1) p).trans (finCongr hd)
  let hk : 2≤r-1 := by omega
  refine ⟨hk,recipe_gram _ hw,e,?_⟩
  intro i j
  have hi : i.val<squareSize (r-1) p := hd.symm ▸ i.isLt
  have hj : j.val<squareSize (r-1) p := hd.symm ▸ j.isLt
  rw [payoff_correct A R hw hk hq]
  apply congrArg Nat.cast
  change _=((if 23≤T then (if h : i.val<squareSize (r-1) p then (if h' : j.val<squareSize (r-1) p then
    (numberedPayoff A R q (r-1) p ⟨i,h⟩ ⟨j,h'⟩).1 else 0) else 0) else if i.val=j.val then q else 0):ℕ)
  rw [ite_eq_left hT,dite_eq_left hi,dite_eq_left hj]
  exact (numberedPayoff_correct A R q (r-1) p (by omega) ⟨i,hi⟩ ⟨j,hj⟩).1.symm

end Patience.Orders.Query
