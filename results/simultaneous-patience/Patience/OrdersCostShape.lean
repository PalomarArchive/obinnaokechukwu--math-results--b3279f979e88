module
public import Patience.OrdersCostSqrt
public import Patience.OrdersBinaryLog

/-! # Meter the geometry stages outside the Hadamard oracle
The square branch threshold, cap bit length, order-minus-one and identity
padding are computed from the supplied binary dimensions and rank. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def spanRun (ell N rank : ℕ) : (ℕ × Bool) × ℕ :=
  let w := ell+5
  let d := minusW w N rank
  let t := plus w d.1 1
  let c := conditional w t.1 23
  ((t.1,c.1.2),d.2+t.2+c.2)

def spanPrice (ell : ℕ) := 52*(ell+5)+2

theorem spanRun_spec {ell N rank : ℕ} (hN : N<2^ell) (hk : rank<2^ell) :
    spanRun ell N rank=((N-rank+1,decide (23≤N-rank+1)),spanPrice ell) := by
  let w := ell+5
  have hw : 2^w=2^ell*32 := by unfold w; rw [pow_add]; rfl
  have hp : 0<2^ell := by positivity
  have hNs : N<2^w := by rw [hw]; omega
  have hks : rank<2^w := by rw [hw]; omega
  have hT : N-rank+1<2^w := by rw [hw]; omega
  have h23 : 23<2^w := by rw [hw]; omega
  simp only [spanRun,←show w=ell+5 from rfl,minusW_spec hNs hks,plus_spec hT,conditional_spec hT h23]
  congr 1
  unfold spanPrice w
  omega

def lengthRun (w r : ℕ) : ℕ × ℕ :=
  let v := logRun w 2 w r
  let z := plus w v.1 1
  (z.1,v.2+z.2)

def lengthPrice (w : ℕ) := w*logCost w+14*w

theorem lengthRun_spec {w r : ℕ} (hw : 3≤w) (hr : r<2^w) :
    (lengthRun w r).1=inputLength r ∧ (lengthRun w r).2≤lengthPrice w := by
  have h₂ : 2<2^w := lt_of_lt_of_le (by decide : 2<2^3) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨hv,hc,hh⟩ := logRun_spec w 2 w r (by omega) (by decide) h₂ (le_refl _) hr
  have small : w+1<2^w := by
    have hbase : ∀ n : ℕ, 3≤n → n+1<2^n := by
      intro n; induction n with
      | zero => omega
      | succ n ih =>
        intro hn
        by_cases e : n=2
        · subst n; decide
        · rw [pow_succ]; have := ih (by omega); omega
    exact hbase w hw
  have hfit : Nat.log 2 r+1<2^w := by omega
  simp only [lengthRun,hv,plus_spec hfit,inputLength,true_and]
  exact Nat.add_le_add_right hc _

/-- Derive the exact parameters k and p and the boundary between the r²
ordinary positions and the pinned groups. -/
def bodyShapeRun (w N r : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let s := mulW w r r
  let l := plus w s.1 r
  let c := plus w l.1 3
  let p := minusW w N c.1
  let k := minusW w r 1
  ((k.1,p.1,s.1),s.2+l.2+c.2+p.2+k.2)

def shapePrice (w : ℕ) := w*(15*w)+70*w+2

theorem bodyShapeRun_spec {w N r : ℕ} (hN : N<2^w) (hf : r*r+r+3≤N) :
    bodyShapeRun w N r=((r-1,padding N r,r*r),shapePrice w) := by
  have h3 : 3<2^w := by omega
  have hr : r<2^w := by omega
  have hs : r*r<2^w := by omega
  have hl : r*r+r<2^w := by omega
  have hc := hf.trans_lt hN
  simp only [bodyShapeRun,mulW_spec hr hr hs,plus_spec hl,plus_spec hc,
    minusW_spec hN hc,minusW_spec hr (show 1<2^w by omega),padding]
  congr 1
  unfold shapePrice
  omega

end Patience.Orders.Binary
