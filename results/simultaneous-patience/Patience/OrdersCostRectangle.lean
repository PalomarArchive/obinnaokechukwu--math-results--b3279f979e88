module
public import Patience.OrdersCostSquare

/-! # Binary outer dispatch of the rectangular payoff
The rectangular extension and identity fallback are charged along with the
core square payoff. The reported subtotal concerns numeric data-gates and
does not estimate allocation, runtime internals or wire construction. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary

def frontRun (w m n i j : ℕ) : (ℕ × Bool × Bool) × ℕ :=
  let b := conditional w m n
  let N := if b.1.2 then n else m
  let x := conditional w i N
  let y := conditional w j N
  ((N,!x.1.2,!y.1.2),b.2+x.2+y.2+2)

def frontPrice (w : ℕ) := 3*(17*w+1)+2

theorem frontRun_spec {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) :
    frontRun w m n i j=((min m n,decide (i<min m n),decide (j<min m n)),frontPrice w) := by
  have hN : min m n<2^w := (min_le_left _ _).trans_lt hm
  have hmn : (if decide (n≤m) then n else m)=min m n := by
    by_cases h : n≤m
    · simp [h]
    · simp [h,min_eq_left (by omega : m≤n)]
  have flip (a b : ℕ) : (!decide (a≤b))=decide (b<a) := by
    by_cases h : a≤b
    · simp [h,show ¬b<a by omega]
    · simp [h,show b<a by omega]
  simp only [frontRun,conditional_spec hm hn,hmn,conditional_spec hi hN,conditional_spec hj hN,flip]
  congr 1
  unfold frontPrice
  omega

@[irreducible] def spanForQuery (w N rank : ℕ) := spanRun w N rank

theorem spanForQuery_spec {w N rank : ℕ} (hN : N<2^w) (hk : rank<2^w) :
    spanForQuery w N rank=((N-rank+1,decide (23≤N-rank+1)),spanPrice w) := by
  unfold spanForQuery
  exact spanRun_spec hN hk

def squareSelectedRun (A w N rank q : ℕ) (hN : N<2^w) (hk : rank<2^w)
    (hpos : 0<rank) (hw : 3<2^w) (i j : Fin N) : ℕ × ℕ :=
  let s := spanForQuery w N rank
  if hs : s.1.2 then
    let T := s.1.1
    have he : T=N-rank+1 := congrArg (fun x : (ℕ×Bool)×ℕ => x.1.1) (spanForQuery_spec hN hk)
    have hT : 23≤T := by
      have hh := congrArg (fun x : (ℕ×Bool)×ℕ => x.1.2) (spanForQuery_spec hN hk)
      rw [←he] at hh
      exact of_decide_eq_true (hh.symm.trans hs)
    let z := squareLargeRun A N T w q hT (by omega) hN hw i j
    (z.1,s.2+z.2)
  else
    let z := eqRun w i j
    (if z.1 then q else 0,s.2+z.2)

def squareSelectedBill (A v w : ℕ) := spanPrice w+eqPrice w+squareLargeBill A v w

theorem squarePlan_geometry {A N T w : ℕ} (d : SquarePlan A N T w) :
    d.k=side A T-1 ∧ d.p=padding N (side A T) := by
  have h : d.k+1=side A T := by rw [d.side_correct,d.cap_correct,side]
  have hd := d.dimension
  unfold squareSize at hd
  rw [h] at hd
  unfold padding
  omega

private theorem numberedValue_congr (A q : ℕ) {R R' k k' p p' : ℕ}
    (hR : R=R') (hk : k=k') (hp : p=p')
    (i j : Fin (squareSize k p)) (i' j' : Fin (squareSize k' p'))
    (hi : i.val=i'.val) (hj : j.val=j'.val) :
    (numberedPayoff A R q k p i j).1=(numberedPayoff A R' q k' p' i' j').1 := by
  subst R'; subst k'; subst p'
  rw [Fin.ext hi,Fin.ext hj]

theorem squareSelectedRun_spec (A w N rank q : ℕ) (hN : N<2^w) (hk : rank<2^w)
    (hpos : 0<rank) (hw : 3<2^w) (hq : q<2^w) (i j : Fin N) :
    (squareSelectedRun A w N rank q hN hk hpos hw i j).1=squarePayoff A N rank q i j ∧
    (squareSelectedRun A w N rank q hN hk hpos hw i j).2≤
      squareSelectedBill A (inputLength (cap (N-rank+1))) w := by
  let T := N-rank+1
  have h := spanForQuery_spec hN hk
  by_cases hT : 23≤T
  · have hTN : T≤N := by unfold T; omega
    have hspan : spanForQuery w N rank=((T,true),spanPrice w) := by simpa [show 23≤N-rank+1 from hT] using h
    obtain ⟨hv,hc⟩ := squareLargeRun_spec A N T w q hT hTN hN hw hq i j
    let d := (squarePlanRun A N T w hT hTN hN).1
    obtain ⟨hdk,hdp⟩ := squarePlan_geometry d
    have hdim : squareSize (side A T-1) (padding N (side A T))=N := by
      rw [←hdk,←hdp]; exact d.dimension
    have hi : i.val<squareSize (side A T-1) (padding N (side A T)) := hdim.symm ▸ i.isLt
    have hj : j.val<squareSize (side A T-1) (padding N (side A T)) := hdim.symm ▸ j.isLt
    simp [squareSelectedRun,hspan, squarePayoff,hT,show N-rank+1=T from rfl,hi,hj]
    constructor
    · rw [hv]
      exact numberedValue_congr A q d.cap_correct hdk hdp _ _ _ _ rfl rfl
    · unfold squareSelectedBill
      omega
  · have hspan : spanForQuery w N rank=((T,false),spanPrice w) := by simpa [show ¬23≤N-rank+1 from hT] using h
    simp only [squareSelectedRun,hspan,Bool.false_eq_true,dite_false,eqRun_spec (i.isLt.trans hN) (j.isLt.trans hN),
      squarePayoff,show ¬23≤N-rank+1 from hT,ite_false,squareSelectedBill]
    simp

@[irreducible] def frontForQuery (w m n i j : ℕ) := frontRun w m n i j

theorem frontForQuery_spec {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) :
    frontForQuery w m n i j=((min m n,decide (i<min m n),decide (j<min m n)),frontPrice w) := by
  unfold frontForQuery
  exact frontRun_spec hm hn hi hj

def rectangleRun (A w m n rank q i j : ℕ) (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<2^w) (hj : j<2^w) (hpos : 0<rank) (hw : 3<2^w) : ℕ × ℕ :=
  let u := frontForQuery w m n i j
  let N := u.1.1
  have he : u=((min m n,decide (i<min m n),decide (j<min m n)),frontPrice w) := frontForQuery_spec hm hn hi hj
  have hv : N=min m n := congrArg (fun x : (ℕ×Bool×Bool)×ℕ => x.1.1) he
  have hN : N<2^w := hv ▸ (min_le_left _ _).trans_lt hm
  if ax : u.1.2.1 then
    if ay : u.1.2.2 then
      have hxi : i<N := by
        rw [he] at ax
        exact hv ▸ of_decide_eq_true ax
      have hyj : j<N := by
        rw [he] at ay
        exact hv ▸ of_decide_eq_true ay
      let z := squareSelectedRun A w N rank q hN hk hpos hw ⟨i,hxi⟩ ⟨j,hyj⟩
      (z.1,u.2+z.2)
    else (q,u.2)
  else (0,u.2)

def rectangleBill (A v w : ℕ) := frontPrice w+squareSelectedBill A v w

theorem rectangleRun_spec (A w m n rank q i j : ℕ) (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<2^w) (hj : j<2^w) (hpos : 0<rank) (hw : 3<2^w) (hq : q<2^w) :
    (rectangleRun A w m n rank q i j hm hn hk hi hj hpos hw).1=rectPayoff A m n rank q i j ∧
    (rectangleRun A w m n rank q i j hm hn hk hi hj hpos hw).2≤
      rectangleBill A (inputLength (cap (min m n-rank+1))) w := by
  let N := min m n
  let u := frontForQuery w m n i j
  have he : u=((N,decide (i<N),decide (j<N)),frontPrice w) := frontForQuery_spec hm hn hi hj
  have hu : u.1.1=N := congrArg (fun x : (ℕ×Bool×Bool)×ℕ => x.1.1) he
  have hN : u.1.1<2^w := hu ▸ ((min_le_left m n).trans_lt hm)
  by_cases hx : i<N
  · by_cases hy : j<N
    · have hx' : i<u.1.1 := hu ▸ hx
      have hy' : j<u.1.1 := hu ▸ hy
      have he' : frontForQuery w m n i j=((N,true,true),frontPrice w) := by
        simpa only [hx,hy,decide_true] using he
      have hxN : i<min m n := hx
      have hyN : j<min m n := hy
      simp [rectangleRun,he',rectPayoff,hxN,hyN]
      obtain ⟨hv,hb⟩ := squareSelectedRun_spec A w u.1.1 rank q hN hk hpos hw hq ⟨i,hx'⟩ ⟨j,hy'⟩
      constructor
      · exact hv.trans (congrArg (fun z => squarePayoff A z rank q i j) hu)
      · have hEn := congrArg (fun z => squareSelectedBill A (inputLength (cap (z-rank+1))) w) hu
        rw [hEn] at hb
        exact Nat.add_le_add_left hb _
    · have he' : frontForQuery w m n i j=((N,true,false),frontPrice w) := by
        simpa only [hx,hy,decide_true,decide_false] using he
      have hxN : i<min m n := hx
      have hyN : ¬j<min m n := hy
      simp [rectangleRun,he',rectPayoff,hxN,hyN,rectangleBill]
  · have he' : frontForQuery w m n i j=((N,false,decide (j<N)),frontPrice w) := by
      simpa only [hx,decide_false] using he
    have hxN : ¬i<min m n := hx
    simp [rectangleRun,he',rectPayoff,hxN,rectangleBill]

end Patience.Orders.Query
