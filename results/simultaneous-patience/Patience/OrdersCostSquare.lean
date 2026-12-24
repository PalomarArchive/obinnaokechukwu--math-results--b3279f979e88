module
public import Patience.OrdersCostNumbered

/-! # Compose the cap, exact padded geometry and numbered square payoff
This counts the underlying numeric gate work. One order preparation supplies
the shape and one supplies the game data; both passes are charged. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary
set_option maxRecDepth 1024
set_option maxHeartbeats 300000

structure SquarePlan (A N T w : ℕ) where
  R : ℕ
  k : ℕ
  p : ℕ
  rr : ℕ
  cap_correct : R=cap T
  hR : 4≤R
  side_correct : k+1=width (recipe A R)
  hk : 2≤k
  hp : p<2^w
  hr : k+1<2^w
  hrr : rr=(k+1)*(k+1)
  square_width : rr<2^w
  dimension : squareSize k p=N

theorem squareSide_eq (A T R r : ℕ) (hR : R=cap T) (hr : r=width (recipe A R)) :
    r=side A T := by rw [hr,hR,side]

theorem squareSide_bound (A N T R r w : ℕ) (hT : 23≤T) (hTN : T≤N) (_hN : N<2^w)
    (hR : R=cap T) (hr : r=width (recipe A R)) :
    r*r+r+3≤N ∧ 4≤r ∧ 4≤R := by
  have hc : 4≤cap T := (le_cap_iff (by omega : 3≤T)).2 hT
  have hRp : 4≤R := hR ▸ hc
  refine ⟨?_,hr ▸ recipe_four A R hRp,hRp⟩
  rw [squareSide_eq A T R r hR hr]
  exact (side_fits A T (by omega) (by omega)).trans hTN

def certifySquare (A N T w R r : ℕ) (s : ℕ×ℕ×ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w)
    (hc : R=cap T) (ho : r=width (recipe A R)) (hs : s=(r-1,padding N r,r*r)) :
    SquarePlan A N T w := by
  obtain ⟨hfit,hr,hR⟩ := squareSide_bound A N T R r w hT hTN hN hc ho
  have hk : s.1=r-1 := congrArg (fun x : ℕ×ℕ×ℕ => x.1) hs
  have hp : s.2.1=padding N r := congrArg (fun x : ℕ×ℕ×ℕ => x.2.1) hs
  have hrr : s.2.2=r*r := congrArg (fun x : ℕ×ℕ×ℕ => x.2.2) hs
  have he : s.1+1=r := by omega
  refine ⟨R,s.1,s.2.1,s.2.2,hc,hR,he.trans ho,by omega,?_,by omega,?_,by omega,?_⟩
  · rw [hp]; exact (Nat.sub_le _ _).trans_lt hN
  · rw [he,hrr]
  · rw [hk,hp,squareSide_eq A T R r hc ho]
    exact exact_dimension A (by omega) (by omega) hTN

@[irreducible] def planCap (w T : ℕ) := capRun w T

theorem planCap_spec {w T : ℕ} (h : T<2^w) :
    planCap w T=(cap T,capPrice w) := by unfold planCap; exact capRun_spec h

@[irreducible] def planOrder (A R : ℕ) (hR : 0<R) : OrderDatum A R×ℕ := orderData A R hR

theorem planOrder_cost (A R : ℕ) (hR : 0<R) :
    (planOrder A R hR).2≤levelBudget A (inputLength R)+prepPoly (inputLength R^(A+1)) (inputLength R)+
      widthBill (inputLength R) (Q A R) := by unfold planOrder; exact orderData_cost A R hR

@[irreducible] def planShape (w N r : ℕ) := bodyShapeRun w N r

theorem planShape_spec {w N r : ℕ} (hN : N<2^w) (hf : r*r+r+3≤N) :
    planShape w N r=((r-1,padding N r,r*r),shapePrice w) := by
  unfold planShape
  exact bodyShapeRun_spec hN hf

theorem datOrder_eq {A R : ℕ} (d : OrderDatum A R) : d.order=width (recipe A R) :=
  d.order_correct.trans (congrArg width d.selected)

def planUsingOrder (A N T w R : ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w)
    (hc : R=cap T) (d : OrderDatum A R) : SquarePlan A N T w×ℕ :=
  let r := d.order
  have ho := datOrder_eq d
  have hfit := (squareSide_bound A N T R r w hT hTN hN hc ho).1
  let s := planShape w N r
  have hs0 := planShape_spec hN hfit
  have hs : s.1=(r-1,padding N r,r*r) := by
    change (planShape w N r).1=_
    rw [hs0]
  (certifySquare A N T w R r s.1 hT hTN hN hc ho hs,s.2)

def squarePlanRun (A N T w : ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w) :
    SquarePlan A N T w × ℕ :=
  let c : ℕ×ℕ := planCap w T
  let R : ℕ := c.1
  have hc0 : c=(cap T,capPrice w) := planCap_spec (hTN.trans_lt hN)
  have hc : R=cap T := by change c.1=cap T; rw [hc0]
  have hR : 4≤R := by rw [hc]; exact (le_cap_iff (by omega : 3≤T)).2 hT
  have hrp : 0<R := (by decide : 0<4).trans_le hR
  let o : OrderDatum A R×ℕ := planOrder A R hrp
  let z := planUsingOrder A N T w R hT hTN hN hc o.1
  (z.1,c.2+o.2+z.2)

def squareSetupBill (A v w : ℕ) :=
  capPrice w+levelBudget A v+prepPoly (v^(A+1)) v+widthBill v (27*v^(A+1))+shapePrice w

theorem squarePlanRun_cost (A N T w : ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w) :
    (squarePlanRun A N T w hT hTN hN).2≤squareSetupBill A (inputLength (cap T)) w := by
  let c := planCap w T
  have hc : c=(cap T,capPrice w) := planCap_spec (hTN.trans_lt hN)
  let R := c.1
  have hcap : R=cap T := congrArg (fun x : ℕ×ℕ => x.1) hc
  have hR : 0<R := (show 0<cap T from ((le_cap_iff (by omega : 3≤T)).2 hT).trans_lt'
    (show 0<4 by decide)) |> (hcap ▸ ·)
  let o := planOrder A R hR
  let r := o.1.order
  have he : r=side A T := by change o.1.order=_; rw [o.1.order_correct,o.1.selected,hcap]; rfl
  have hfit : r*r+r+3≤N := by
    rw [he]; exact (side_fits A T (by omega) (hcap ▸ hR)).trans hTN
  have hs := planShape_spec hN hfit
  have ho := planOrder_cost A R hR
  change o.2≤_ at ho
  unfold Q at ho
  have hv := congrArg inputLength hcap
  rw [hv] at ho
  have hh : c.2=capPrice w := congrArg (fun x : ℕ×ℕ => x.2) hc
  change c.2+o.2+(planShape w N r).2≤_
  rw [hh,hs]
  unfold squareSetupBill
  omega

def squareLargeRun (A N T w q : ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w)
    (hw : 3<2^w) (i j : Fin N) : ℕ × ℕ :=
  let b := squarePlanRun A N T w hT hTN hN
  let d := b.1
  let x := numberedActionRun w d.k d.p d.rr (i.cast d.dimension.symm)
    d.hrr d.hr d.hp (i.isLt.trans hN) d.square_width (by omega)
  let y := numberedActionRun w d.k d.p d.rr (j.cast d.dimension.symm)
    d.hrr d.hr d.hp (j.isLt.trans hN) d.square_width (by omega)
  let z := gameRun A d.R w q d.hR d.hk hw d.side_correct d.hr x.1 y.1
  (z.1,b.2+x.2+y.2+z.2)

def squareLargeBill (A v w : ℕ) :=
  squareSetupBill A v w+2*labelPrice w+gameBill A v w

theorem squareLargeRun_spec (A N T w q : ℕ) (hT : 23≤T) (hTN : T≤N) (hN : N<2^w)
    (hw : 3<2^w) (hq : q<2^w) (i j : Fin N) :
    let b := squarePlanRun A N T w hT hTN hN
    let d := b.1
    (squareLargeRun A N T w q hT hTN hN hw i j).1=
      (numberedPayoff A d.R q d.k d.p (i.cast d.dimension.symm) (j.cast d.dimension.symm)).1 ∧
    (squareLargeRun A N T w q hT hTN hN hw i j).2≤squareLargeBill A (inputLength (cap T)) w := by
  intro b d
  let x := numberedActionRun w d.k d.p d.rr (i.cast d.dimension.symm)
    d.hrr d.hr d.hp (i.isLt.trans hN) d.square_width (by omega)
  let y := numberedActionRun w d.k d.p d.rr (j.cast d.dimension.symm)
    d.hrr d.hr d.hp (j.isLt.trans hN) d.square_width (by omega)
  let z := gameRun A d.R w q d.hR d.hk hw d.side_correct d.hr x.1 y.1
  obtain ⟨hx,hxc⟩ := numberedActionRun_spec w d.k d.p d.rr (i.cast d.dimension.symm)
    d.hrr d.hr d.hp (i.isLt.trans hN) d.square_width (by omega)
  obtain ⟨hy,hyc⟩ := numberedActionRun_spec w d.k d.p d.rr (j.cast d.dimension.symm)
    d.hrr d.hr d.hp (j.isLt.trans hN) d.square_width (by omega)
  obtain ⟨hz,hzc⟩ := gameRun_spec A d.R w q d.hR d.hk hw d.side_correct d.hr hq d.hp.le x.1 y.1
  have hb := squarePlanRun_cost A N T w hT hTN hN
  change z.2≤_ at hzc
  rw [congrArg inputLength d.cap_correct] at hzc
  constructor
  · change z.1=_
    change z.1=payoff A d.R q x.1 y.1 at hz
    change x.1=_ at hx
    change y.1=_ at hy
    rw [hz,hx,hy]
    exact ((numberedPayoff_correct A _ _ _ _ (by have := d.hR; omega) _ _).1).symm
  · change b.2+x.2+y.2+z.2≤_
    change b.2≤_ at hb
    change x.2≤_ at hxc
    change y.2≤_ at hyc
    change z.2≤_ at hzc
    unfold squareLargeBill
    omega

end Patience.Orders.Query
