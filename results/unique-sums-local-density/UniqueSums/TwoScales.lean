module

public import UniqueSums.Crossing

@[expose] public section

/-! # From crossings to the two-scale product estimate
The finite lemma needs just D ≤ d and 32d < s. In particular it applies without a separate
positive-deficit hypothesis, which matters when the extremal limsup equals two. -/
namespace UniqueSums.Extremal
open scoped Classical

noncomputable def F (A B : Set ℕ) (n : ℕ) : ℕ := min (initial A n).card (initial B n).card

theorem two_scale {A B : Set ℕ} (hu : PairUnique A B) {N s d : ℕ} (hs : 4*s≤N)
    (hd : 0<d) (hD : D A B N≤d) (hgap : 32*d<s) :
    F A B s*F A B (32*d)≤66*d := by
  let y:=32*d
  let a:=(initial A s).card; let b:=(initial B s).card
  let u:=(initial A y).card; let v:=(initial B y).card
  let D':=D A B N
  have hys : y≤s := by dsimp [y]; omega
  have h1 : u≤a := Finset.card_le_card (initial_mono A hys)
  have h2 : v≤b := Finset.card_le_card (initial_mono B hys)
  have hcross := crossing_budget hu N s y hs hys
  change y*(a-u)*(b-v)≤4*s*D' at hcross
  have hpay : 8*((a-u)*(b-v))≤s := by
    have hh : (4*d)*(8*((a-u)*(b-v))) ≤ (4*d)*s := by
      calc _=y*(a-u)*(b-v) := by dsimp [y]; ring
           _ ≤ 4*s*D' := hcross
           _ ≤ 4*d*s := by simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (4*s) hD
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  have hlow := (corner_bounds hu (N:=N) (t:=s) (by omega)).1
  have hhigh := (corner_bounds hu (N:=N) (t:=y) (by dsimp [y]; omega)).2.1
  change s+1≤(square A B s).card+D' at hlow
  change (square A B y).card≤y+D' at hhigh
  rw [square,Finset.card_product] at hlow hhigh
  change s+1≤a*b+D' at hlow; change u*v≤y+D' at hhigh
  have hD' : D'≤d := hD
  have large : a≤2*u ∨ b≤2*v := by
    by_contra! h
    have H1:=Nat.sub_add_cancel h1
    have H2:=Nat.sub_add_cancel h2
    have ha : a≤2*(a-u) := by omega
    have hb : b≤2*(b-v) := by omega
    have hh:=Nat.mul_le_mul ha hb
    nlinarith only [hh,hpay,hlow,hD',hgap]
  change min a b*min u v≤66*d
  rcases large with h|h
  · calc _ ≤ a*v := Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
         _ ≤ 2*u*v := Nat.mul_le_mul_right v h
         _ ≤ _ := by dsimp [y] at hhigh; nlinarith only [hhigh,hD']
  · calc _ ≤ b*u := Nat.mul_le_mul (min_le_right ..) (min_le_left ..)
         _ ≤ 2*v*u := Nat.mul_le_mul_right u h
         _ ≤ _ := by dsimp [y] at hhigh; nlinarith only [hhigh,hD']

end UniqueSums.Extremal
