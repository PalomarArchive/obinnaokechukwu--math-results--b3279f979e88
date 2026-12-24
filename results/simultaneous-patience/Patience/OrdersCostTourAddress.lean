module
public import Patience.OrdersCostAddress

/-! # Meter the small tour-address computation
The first destination and the successor of an arrow each take a fixed
number of binary additions/comparisons. These exist before any field sign
is fetched; no tour enumeration is part of a single address query. -/
@[expose] public section
namespace Patience.Orders.Binary
open Tour

def eqRun (w x y : ℕ) : Bool × ℕ :=
  let a := conditional w x y
  let b := conditional w y x
  (a.1.2 && b.1.2,a.2+b.2+1)

def eqPrice (w : ℕ) := 2*(17*w+1)+1

theorem eqRun_spec {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    eqRun w x y=(decide (x=y),eqPrice w) := by
  simp only [eqRun,eqPrice,conditional_spec hx hy,conditional_spec hy hx]
  congr 1
  · by_cases h : x=y
    · subst y; simp
    · by_cases hxy : x≤y
      · have hn : ¬ (y≤x) := by omega
        simp [h,hxy,hn]
      · simp [h,hxy]
  · omega

def columnRun (w g j : ℕ) : ℕ × ℕ :=
  let b := conditional w j g
  if b.1.2 then (j,b.2) else
    let x := plus w j 1
    (x.1,b.2+x.2)

theorem columnRun_spec {w g j : ℕ} (hg : g<2^w) (hj : j+1<2^w) :
    (columnRun w g j).1=targetColumn g j ∧ (columnRun w g j).2≤31*w+1 := by
  simp only [columnRun,conditional_spec (show j<2^w by omega) hg,targetColumn]
  by_cases h : j<g
  · have hn : ¬g≤j := by omega
    simp [h,hn,plus_spec hj]
    omega
  · have hn : g≤j := by omega
    simp [h,hn]
    omega

def firstRun (w g : ℕ) : ℕ × ℕ :=
  let t := eqRun w g 1
  (if t.1 then 2 else 1,t.2)

theorem firstRun_spec {w g : ℕ} (hg : g<2^w) (hw : 1<2^w) :
    firstRun w g=(firstTarget g,eqPrice w) := by
  simp [firstRun,eqRun_spec hg hw,firstTarget]

def wrapRun (w r v : ℕ) : ℕ × ℕ :=
  let k := plus w v 1
  let t := eqRun w k.1 r
  (if t.1 then 0 else k.1,k.2+t.2)

theorem wrapRun_spec {w r v : ℕ} (hr : r<2^w) (hv : v+1<2^w) :
    wrapRun w r v=(wrap r v,14*w+eqPrice w) := by
  simp [wrapRun,plus_spec hv,eqRun_spec hv hr,wrap]

def successorRun (w r i j : ℕ) : Option ℕ × ℕ :=
  let a := conditional w 0 i
  if a.1.2 then
    let z := wrapRun w r j
    (some z.1,a.2+z.2)
  else
    let b := conditional w 0 j
    if b.1.2 then
      let n := plus w i 1
      let c := eqRun w n.1 r
      (if c.1 then none else some n.1,a.2+b.2+n.2+c.2)
    else
      let c := conditional w i j
      if !c.1.2 then (some i,a.2+b.2+c.2+1) else
        let z := wrapRun w r i
        (some z.1,a.2+b.2+c.2+z.2+1)

def successorPrice (w : ℕ) := 3*(17*w+1)+(14*w+eqPrice w)+1

theorem successorRun_spec {w r i j : ℕ} (hr : r<2^w) (hi : i+1<2^w) (hj : j+1<2^w) :
    (successorRun w r i j).1=successorTarget r i j ∧ (successorRun w r i j).2≤successorPrice w := by
  have hn : 0<2^w := by positivity
  have hi' : i<2^w := by omega
  have hj' : j<2^w := by omega
  unfold successorRun successorTarget successorPrice
  simp only [conditional_spec hn hi',conditional_spec hn hj',conditional_spec hi' hj',
    wrapRun_spec hr hi,wrapRun_spec hr hj,plus_spec hi,eqRun_spec hi hr]
  by_cases ze : i=0
  · simp [ze]
    omega
  · have zne : ¬ i≤0 := by omega
    simp only [ze,zne,decide_false,Bool.false_eq_true,ite_false]
    by_cases z : j=0
    · simp [z]
      omega
    · have zn : ¬ j≤0 := by omega
      simp only [z,zn,decide_false,Bool.false_eq_true,ite_false]
      by_cases hb : i<j
      · have hnb : ¬ (j ≤ i) := by omega
        simp [hnb,hb]
        omega
      · have hnb : j ≤ i := by omega
        simp [hnb,hb]
        omega

end Patience.Orders.Binary
