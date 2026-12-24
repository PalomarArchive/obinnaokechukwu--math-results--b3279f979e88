module
public import Patience.OrdersBinaryPositive

/-! # The admissible order cap by metered integer square root
The square root scans binary places from most to least significant. A trial
digit is set exactly when the candidate square lies below the original
input. Constants at each place (one-hot words) are fixed wiring. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

/-- Saturating subtraction uses the same counted trial subtractor as division. -/
def minusW (w x y : ℕ) : ℕ × ℕ :=
  let c := conditional w x y
  (if c.1.2 then c.1.1 else 0,c.2+4*w)

theorem minusW_spec {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    minusW w x y=(x-y,21*w+1) := by
  rw [minusW,conditional_spec hx hy]
  by_cases h : y≤x
  · simp [h,show ¬x<y by omega]; omega
  · simp [h,Nat.sub_eq_zero_of_le (by omega : x≤y)]; omega

def sqrtWidth (w : ℕ) := 2*w+1
def sqrtPrice (w : ℕ) := 14*w+w*(15*w)+(17*w+1)+4*w

def sqrtScan (w a : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,r => (r,0)
  | n+1,r =>
    let b := plus w r (2^n)
    let s := mulW w b.1 b.1
    let c := conditional w a s.1
    let z := sqrtScan w a n (if c.1.2 then b.1 else r)
    (z.1,b.2+s.2+c.2+4*w+z.2)

theorem sqrtScan_spec (w a n r : ℕ) (ha : a<2^w)
    (hf : r+2^n≤2^(w/2)) (hl : r≤a.sqrt) (hu : a.sqrt<r+2^n) :
    sqrtScan w a n r=(a.sqrt,n*sqrtPrice w) := by
  induction n generalizing r with
  | zero =>
    have hr : r=a.sqrt := by simp at hu; omega
    simp [sqrtScan,hr]
  | succ n ih =>
    let b := r+2^n
    have hf' : r+2^n+2^n≤2^(w/2) := by simpa only [pow_succ,Nat.mul_two,←Nat.add_assoc] using hf
    have hub : a.sqrt<r+2^n+2^n := by simpa only [pow_succ,Nat.mul_two,←Nat.add_assoc] using hu
    have hfit : b<2^(w/2) := by
      have : 0<2^n := by positivity
      dsimp [b]
      omega
    have hb : b<2^w := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hs : b*b<2^w := by
      have hsq : b*b<2^(w/2)*2^(w/2) := by
        exact (Nat.mul_le_mul_left b hfit.le).trans_lt (Nat.mul_lt_mul_of_pos_right hfit (by positivity))
      rw [←pow_add] at hsq
      exact hsq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hx : plus w r (2^n)=(b,14*w) := plus_spec hb
    simp only [sqrtScan,hx,mulW_spec hb hb hs,conditional_spec ha hs]
    by_cases h : b*b≤a
    · have hz := ih b hf' (Nat.le_sqrt.2 h) hub
      simp only [h,decide_true,ite_true,hz]
      congr 1
      unfold sqrtPrice
      ring
    · have hr : r+2^n≤2^(w/2) := hfit.le
      have hlow : a.sqrt<r+2^n := Nat.sqrt_lt.2 (Nat.lt_of_not_ge h)
      simp only [h,decide_false,Bool.false_eq_true,ite_false,ih r hr hl hlow]
      congr 1
      unfold sqrtPrice
      ring

/-- For a binary input of at most ell bits, compute its integer square root.
The work width leaves room for every trial square, even rejected ones. -/
def sqrtRun (ell a : ℕ) := sqrtScan (sqrtWidth ell) a ell 0

theorem sqrtRun_spec {ell a : ℕ} (ha : a<2^ell) :
    sqrtRun ell a=(a.sqrt,ell*sqrtPrice (sqrtWidth ell)) := by
  have h : sqrtWidth ell/2=ell := by unfold sqrtWidth; omega
  apply sqrtScan_spec
  · exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by unfold sqrtWidth; omega))
  · simp [h]
  · omega
  · simpa only [zero_add] using (Nat.sqrt_le_self a).trans_lt ha

/-- Calculate the same cap as the rectangular payoff routine, including
the scale-and-translate work and final binary division. -/
def capRun (ell t : ℕ) : ℕ × ℕ :=
  let w := ell+3
  let d := minusW w t 3
  let m := mulW w 4 d.1
  let a := plus w m.1 1
  let s := sqrtRun w a.1
  let v := minusW w s.1 1
  let q := pairAddress w v.1 2
  (q.1.1,d.2+m.2+a.2+s.2+v.2+q.2)

def capPrice (ell : ℕ) : ℕ :=
  let w := ell+3
  2*(21*w+1)+w*(15*w)+14*w+w*sqrtPrice (sqrtWidth w)+D w

theorem capRun_spec {ell t : ℕ} (ht : t<2^ell) :
    capRun ell t=(Query.cap t,capPrice ell) := by
  let w := ell+3
  have hw : 2^w=2^ell*8 := by unfold w; rw [pow_add]; rfl
  have hbound : 4*(t-3)+1<2^w := by rw [hw]; omega
  have ht' : t<2^w := by rw [hw]; omega
  have hfour : 4<2^w := by
    rw [hw]
    have : 0<2^ell := by positivity
    omega
  have hm : t-3<2^w := by omega
  have hh := (Nat.sqrt_le_self (4*(t-3)+1)).trans_lt hbound
  have hv : (4*(t-3)+1).sqrt-1<2^w := by omega
  unfold capRun
  change (let d := minusW w t 3
          let m := mulW w 4 d.1
          let a := plus w m.1 1
          let s := sqrtRun w a.1
          let v := minusW w s.1 1
          let q := pairAddress w v.1 2
          (q.1.1,d.2+m.2+a.2+s.2+v.2+q.2)) = _
  simp only [minusW_spec ht' (show 3<2^w by omega),mulW_spec hfour hm (show 4*(t-3)<2^w by omega),
    plus_spec hbound,sqrtRun_spec hbound,minusW_spec hh (show 1<2^w by omega),
    pairAddress_spec hv (show 0<2 by decide) (show 2<2^w by omega)]
  congr 1
  unfold capPrice D
  change _ = 2*(21*w+1)+w*(15*w)+14*w+w*sqrtPrice (sqrtWidth w)+w*(17*(w+1)+1)
  omega

end Patience.Orders.Binary
