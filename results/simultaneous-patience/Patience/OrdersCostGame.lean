module
public import Patience.OrdersCostEntry

/-! # Metered payoff on the original typed game
This composes real setup, the bounded sign transcript, the corresponding
ordered bits, and the final payoff. It is a charged data-gate computation,
not a simulation of the Lean evaluator or a bit-level memory machine. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary TourOracle TourBorder

def gameRun (A R w q : ℕ) (hR : 4≤R) {k p : ℕ} (hk : 2≤k) (hw : 3<2^w)
    (hr : k+1=width (recipe A R)) (hf : k+1<2^w)
    (x y : TourAction k p) : ℕ × ℕ :=
  let d := orderData A R (by omega)
  let fs := d.1.factors
  have hfs : fs=recipe A R := d.1.selected
  let v := inputLength R
  let t := rawTraceRun w (k+1) (rawAction x) (rawAction y)
  have hwidth : width fs<2^v := by
    rw [hfs]
    exact (recipe_fits A R (by omega)).trans_lt (inputLength_bits (by omega : 0<R)).2
  have ht : t.1=trace x y := (rawTraceRun_spec hw hf x y).1
  have hs : InOrder (width fs) t.1 := by
    rw [ht,hfs,←hr]
    exact trace_in_order hk x y
  let b := readBitsRun v fs d.1.suffixes d.1.suffixes_correct hwidth t.1 hs
  let z := termRun w q (rawAction x) (rawAction y) b.1
  (z.1,d.2+t.2+b.2+z.2)

def gameBill (A v w : ℕ) :=
  let T := v^(A+1)
  levelBudget A v+prepPoly T v+widthBill v (27*T)+tracePrice w+
    3*(2*D v+B v (27*T)+5)*v+(bodyPrice w+6+(21*w+1))

theorem gameRun_spec (A R w q : ℕ) (hR : 4≤R) {k p : ℕ} (hk : 2≤k) (hw : 3<2^w)
    (hr : k+1=width (recipe A R)) (hf : k+1<2^w) (hq : q<2^w) (hp : p≤2^w)
    (x y : TourAction k p) :
    (gameRun A R w q hR hk hw hr hf x y).1=payoff A R q x y ∧
    (gameRun A R w q hR hk hw hr hf x y).2≤gameBill A (inputLength R) w := by
  let d := orderData A R (by omega)
  let fs := d.1.factors
  have hfs : fs=recipe A R := d.1.selected
  let v := inputLength R
  let t := rawTraceRun w (k+1) (rawAction x) (rawAction y)
  have hwidth : width fs<2^v := by
    rw [hfs]
    exact (recipe_fits A R (by omega)).trans_lt (inputLength_bits (by omega : 0<R)).2
  have hv : 3<2^v := (by omega : 3<R).trans ((inputLength_bits (by omega : 0<R)).2)
  obtain ⟨ht,htc⟩ := rawTraceRun_spec hw hf x y
  have ht' : t.1=trace x y := ht
  have hs : InOrder (width fs) t.1 := by
    rw [ht',hfs,←hr]
    exact trace_in_order hk x y
  let b := readBitsRun v fs d.1.suffixes d.1.suffixes_correct hwidth t.1 hs
  obtain ⟨hb,hbc⟩ := readBitsRun_spec v (Q A R) hv fs d.1.suffixes d.1.suffixes_correct hwidth
    (fun m hm => field_size_in_recipe A R (hfs ▸ hm)) t.1 hs
  have he : b.1=(trace x y).map (answerAt (oracle (recipe A R))) := by
    change b.1= t.1.map (answerAt (oracle fs)) at hb
    rw [hb,ht',hfs]
  have hl : t.1.length≤3 := ht' ▸ trace_length x y
  have hlen : fs.length≤v := by
    rw [hfs]
    exact (recipe_length A R (by omega)).trans (Nat.le_succ _)
  have hcb := hbc.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hl) hlen)
  let z := termRun w q (rawAction x) (rawAction y) b.1
  have hz : z.1=payoff A R q x y ∧ z.2≤bodyPrice w+6+(21*w+1) := by
    unfold z
    rw [he]
    exact termRun_spec _ q (by omega) hq hf hp x y
  exact ⟨hz.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (orderData_cost A R (by omega)) htc) hcb) hz.2⟩

end Patience.Orders.Query
