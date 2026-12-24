module
public import Patience.OrdersCostRadix
public import Patience.OrdersCostArithmetic

/-! # The selected Hadamard order and a specified sign, with setup charged
This is the data-gate version of the manuscript's selected-order routine.
Programming-language loop, allocation, and memory costs are outside this
semantics, as is the fixed-size conference table implementation. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary

structure OrderDatum (A R : ℕ) where
  factors : List Factor
  order : ℕ
  suffixes : List (Factor × ℕ × ℕ)
  selected : factors=recipe A R
  order_correct : order=width factors
  suffixes_correct : suffixes=radices factors

/-- Compute the ordered factors, count all greedy arithmetic, and
initialize the suffix widths once for mixed-radix reads. -/
def orderData (A R : ℕ) (hR : 0<R) : OrderDatum A R × ℕ :=
  let w := inputLength R
  let o := orderFromBits A R w
  have ho : o.1=recipe A R := (orderFromBits_spec A R hR).1
  have hw : width o.1<2^w := by
    rw [show o.1=recipe A R from ho]
    exact (recipe_fits A R hR).trans_lt (inputLength_bits hR).2
  let d := widthsRun w o.1
  have hd := (widthsRun_spec w (Q A R) o.1 hw
    (fun j hj => field_size_in_recipe A R (ho ▸ hj))).1
  have hsize : d.1.1=width o.1 :=
    congrArg (fun x : ℕ × List (Factor×ℕ×ℕ) => x.1) hd
  have hrad : d.1.2=radices o.1 :=
    congrArg (fun x : ℕ × List (Factor×ℕ×ℕ) => x.2) hd
  (⟨o.1,d.1.1,d.1.2,ho,hsize,hrad⟩,o.2+d.2)

def widthBill (w T : ℕ) := w*(widthPrice w T+14*w+w*(15*w))

theorem orderData_cost (A R : ℕ) (hR : 0<R) :
    (orderData A R hR).2≤levelBudget A (inputLength R)+prepPoly (inputLength R^(A+1)) (inputLength R)+
      widthBill (inputLength R) (Q A R) := by
  let w := inputLength R
  let o := orderFromBits A R w
  obtain ⟨ho,hb⟩ := orderFromBits_spec A R hR
  have hc : o.2≤levelBudget A w+prepPoly (w^(A+1)) w := by
    rw [prepPoly_eq] at hb
    exact hb.trans (Nat.add_le_add_left (prepPoly_mono (levels_poly_bits A R) w) _)
  have hw : width o.1<2^w := by
    rw [show o.1=recipe A R from ho]
    exact (recipe_fits A R hR).trans_lt (inputLength_bits hR).2
  have hf := (widthsRun_spec w (Q A R) o.1 hw
    (fun j hj => field_size_in_recipe A R (ho ▸ hj))).2
  have hl : o.1.length≤w := by
    rw [show o.1=recipe A R from ho]
    exact (recipe_length A R hR).trans (Nat.le_succ _)
  apply Nat.add_le_add hc
  exact hf.trans (Nat.mul_le_mul_right _ hl)

/-- Return the selected matrix order as well as the sign of its addressed entry. -/
def hadamardRun (A R : ℕ) (hR : 4≤R) (i j : Fin (width (recipe A R))) : (ℕ × Bool) × ℕ :=
  let p := orderData A R (by omega)
  let fs := p.1.factors
  let w := inputLength R
  have he : fs=recipe A R := p.1.selected
  have hw : width fs<2^w := by
    rw [he]
    exact (recipe_fits A R (by omega)).trans_lt (inputLength_bits (by omega : 0<R)).2
  let b := radixSign w fs p.1.suffixes p.1.suffixes_correct hw (i.cast (congrArg width he.symm)) (j.cast (congrArg width he.symm))
  ((p.1.order,b.1),p.2+b.2)

def hadamardBill (A w : ℕ) :=
  let T := w^(A+1)
  levelBudget A w+prepPoly T w+widthBill w (27*T)+w*(2*D w+B w (27*T)+5)

theorem hadamardRun_spec (A R : ℕ) (hR : 4≤R) (i j : Fin (width (recipe A R))) :
    (hadamardRun A R hR i j).1=(width (recipe A R),oracle (recipe A R) i j) ∧
      (hadamardRun A R hR i j).2≤hadamardBill A (inputLength R) := by
  let p := orderData A R (by omega)
  let fs := p.1.factors
  let w := inputLength R
  have he : fs=recipe A R := p.1.selected
  have hw : width fs<2^w := by
    rw [he]
    exact (recipe_fits A R (by omega)).trans_lt (inputLength_bits (by omega : 0<R)).2
  have hw₀ : 3<2^w := (by omega : 3<R).trans ((inputLength_bits (by omega : 0<R)).2)
  have hlen : fs.length≤w := by
    rw [he]
    exact (recipe_length A R (by omega)).trans (Nat.le_succ _)
  obtain ⟨hv,hc⟩ := radixSign_spec w (Q A R) hw₀ fs p.1.suffixes p.1.suffixes_correct hw
    (fun m hm => field_size_in_recipe A R (he ▸ hm)) (i.cast (congrArg width he.symm)) (j.cast (congrArg width he.symm))
  have hs : tensor fs (i.cast (congrArg width he.symm)) (j.cast (congrArg width he.symm))=oracle (recipe A R) i j := by
    exact (oracle_on fs (i.cast (congrArg width he.symm)) (j.cast (congrArg width he.symm))).symm.trans (congrArg (fun ys => oracle ys i j) he)
  constructor
  · exact Prod.ext (p.1.order_correct.trans (congrArg width he)) (hv.trans hs)
  · exact Nat.add_le_add (orderData_cost A R (by omega)) (hc.trans (Nat.mul_le_mul_right _ hlen))

end Patience.Orders.Query
