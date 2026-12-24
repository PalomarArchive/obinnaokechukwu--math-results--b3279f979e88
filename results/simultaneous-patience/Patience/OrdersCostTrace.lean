module
public import Patience.OrdersCostTourAddress

/-! # Meter construction of the exact three-query physical transcript
Only the raw tags and a fixed number of bounded binary comparisons and
additions are needed to construct the list that drives the sign oracle. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary Tour TourOracle TourBorder

def firstReadRun (w u g : ℕ) : List Address × ℕ :=
  let a := firstRun w g
  let c := columnRun w g a.1
  ([(u,c.1)],a.2+c.2)

def firstReadPrice (w : ℕ) := eqPrice w+31*w+1

theorem firstReadRun_spec (w u g : ℕ) (hw : 3<2^w) (hg : g<2^w) :
    (firstReadRun w u g).1=[(u,targetColumn g (firstTarget g))] ∧
    (firstReadRun w u g).2≤firstReadPrice w := by
  have hx : firstTarget g+1<2^w := by unfold firstTarget; split <;> omega
  obtain ⟨hv,hc⟩ := columnRun_spec hg hx
  simp only [firstReadRun,firstRun_spec hg (show 1<2^w by omega),hv,true_and]
  unfold firstReadPrice
  omega

def mainReadRun (w r u g v h : ℕ) : List Address × ℕ :=
  let e := eqRun w g h
  if e.1 then ([],e.2) else
    let s := successorRun w r h g
    match s.1 with
    | none => ([],e.2+s.2)
    | some n =>
      let a := columnRun w g n
      let b := columnRun w h g
      ([(u,a.1),(v,b.1)],e.2+s.2+a.2+b.2)

def mainReadPrice (w : ℕ) := eqPrice w+successorPrice w+2*(31*w+1)

theorem mainReadRun_spec {w k : ℕ} (hx : k+1<2^w) (x y : Fin (k+1) × Fin (k+1)) :
    (mainReadRun w (k+1) x.1 x.2 y.1 y.2).1=mainReads x y ∧
    (mainReadRun w (k+1) x.1 x.2 y.1 y.2).2≤mainReadPrice w := by
  have hg : x.2.val+1<2^w := (Nat.succ_le_of_lt x.2.isLt).trans_lt hx
  have hh : y.2.val+1<2^w := (Nat.succ_le_of_lt y.2.isLt).trans_lt hx
  have hgg : x.2.val<2^w := by omega
  have hhh : y.2.val<2^w := by omega
  have hc : x.2.val=y.2.val ↔ x.2=y.2 := Fin.val_inj
  obtain ⟨hs,hb⟩ := successorRun_spec hx hh hg
  unfold mainReadRun mainReads mainReadPrice
  simp only [eqRun_spec hgg hhh,hc,hs]
  by_cases h : x.2=y.2
  · simp [h]; omega
  · simp only [h,decide_false,Bool.false_eq_true,ite_false]
    cases hn : successorTarget (k+1) y.2 x.2 with
    | none => simp only [true_and]; omega
    | some n =>
      have he : admissibleArrow (k+1) y.2 x.2 :=
        ⟨y.2.isLt,x.2.isLt,fun e => h (Fin.ext e.symm)⟩
      have hgood := (valid_successor he hn).2.1
      have hnew : n+1<2^w := by omega
      obtain ⟨h1,h1b⟩ := columnRun_spec hgg hnew
      obtain ⟨h2,h2b⟩ := columnRun_spec hhh hg
      simp only [h1,h2,true_and]
      omega

def rawTraceRun (w r : ℕ) (x y : RawAction) : List Address × ℕ :=
  let row := match x with
    | .grid u g => firstReadRun w u g
    | _ => ([],0)
  let main := match x,y with
    | .grid u g,.grid v h => mainReadRun w r u g v h
    | .grid u g,.right => firstReadRun w u g
    | _,_ => ([],0)
  (row.1++main.1,row.2+main.2)

def tracePrice (w : ℕ) := 2*firstReadPrice w+mainReadPrice w

theorem rawTraceRun_spec {w k p : ℕ} (hw : 3<2^w) (hk : k+1<2^w) (x y : TourAction k p) :
    (rawTraceRun w (k+1) (rawAction x) (rawAction y)).1=trace x y ∧
    (rawTraceRun w (k+1) (rawAction x) (rawAction y)).2≤tracePrice w := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;>
    rcases y with _|⟨⟨⟩⟩|⟨(((a|b)|c)|⟨⟩)⟩ <;>
    simp [rawTraceRun,rawAction,trace,rowReads,bodyReads,coreReads,padReads,firstReads,tracePrice]
  all_goals have h := firstReadRun_spec w i.1 i.2 hw (i.2.isLt.trans hk)
  all_goals try
    have hm := mainReadRun_spec hk i a
    simp [h.1,hm.1]; omega
  all_goals simp [h.1]; omega

end Patience.Orders.Query
