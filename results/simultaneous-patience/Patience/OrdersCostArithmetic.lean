module
public import Patience.OrdersBinaryLevel

/-! # Polynomial bit-gate budget for the selected arithmetic and field dataflow
This combines the charged stock and greedy order arithmetic with the earlier
charged sign-query routines. The bill does not include tensor suffix widths,
physical address setup, control/list traversal, or fixed finite-table wiring. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query TourOracle TourBorder

/-- The same arithmetic budget as recipeBudget, with no reference to the
numeric cap: only a maximum level count L and a binary width ell. -/
def prepPoly (L ell : ℕ) :=
  let w := 96*L^2+ell+13
  let op := w*(15*w)+14*w
  let ex := (4*L+21)*op
  let cmp := 2*(w*(15*w))+17*w+1
  let st := L*(2*L+18)*op
  L*(st+17*w+1)+(st+D w+w*logCost w+w*(w*(15*w)))+
    L*(st+12*(ex+cmp)+ex+w*(15*w))

theorem prepPoly_eq (L R : ℕ) : recipeBudget L R=prepPoly L (inputLength R) := rfl

theorem prepPoly_mono {x y : ℕ} (h : x≤y) (ell : ℕ) : prepPoly x ell ≤ prepPoly y ell := by
  unfold prepPoly logCost D
  dsimp
  gcongr

/-- An explicit expression using only +, *, and fixed powers of bit length.
The exponent A is fixed independently of the binary input. -/
def polynomial (A ell : ℕ) :=
  let T := ell^(A+1)
  levelBudget A ell+prepPoly T ell+3*(ell*(2*D ell+B ell (27*T)+5))

/-- Width ell is the number of bits of the supplied binary cap. -/
def totalPayoff (A R ell q : ℕ) {k p : ℕ} (x y : TourAction k p) : ℕ × ℕ :=
  let c := orderFromBits A R ell
  let z := queryReads (signAt ell c.1) (trace x y)
  (entry (cache z.1) q x y,c.2+z.2)

theorem totalPayoff_spec (A R q : ℕ) (hR : 4≤R) {k p : ℕ} (x y : TourAction k p) :
    let ell := inputLength R
    (totalPayoff A R ell q x y).1=payoff A R q x y ∧
    (totalPayoff A R ell q x y).2≤polynomial A ell := by
  intro ell
  obtain ⟨he,hb⟩ := orderFromBits_spec A R (by omega)
  have hL := levels_poly_bits A R
  have hh := prepPoly_mono hL ell
  rw [prepPoly_eq] at hb
  have hb' := hb.trans (Nat.add_le_add_left hh (levelBudget A ell))
  obtain ⟨ha,hc⟩ := queryReads_spec (signAt ell (recipe A R)) (oracle (recipe A R)) (signBound A R)
    (trace x y) (signAt_spec A R hR)
  have hl : Nat.log 2 R≤ell := Nat.le_succ _
  have hv := (Nat.mul_le_mul_right _ (trace_length x y)).trans (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_right (2*D ell+B ell (27*ell^(A+1))+5) hl))
  change (orderFromBits A R ell).1=recipe A R at he
  simp only [totalPayoff,he]
  exact ⟨trace_suffices _ _ _ _ _ ha,Nat.add_le_add hb' (hc.trans hv)⟩

end Patience.Orders.Binary
