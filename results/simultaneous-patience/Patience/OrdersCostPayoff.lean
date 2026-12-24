module
public import Patience.OrdersCostTrace

/-! # Evaluate the physical payoff from its sign transcript
The list of (at most three) answer bits is consumed in order. The successor
and column arithmetic used to fetch it is not performed again. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary Tour TourOracle TourBorder

def answerAt (B : Oracle) (a : Address) := B a.1 a.2

def rowBit : RawAction → Bool → Bool
  | .outside,_ | .pad _,_ => false
  | .grid _ _,s => !s
  | _,_ => true

def columnBit : RawAction → Bool
  | .outside | .pin _ | .pad _ => false
  | _ => true

def bodyRun (w q : ℕ) : RawAction → RawAction → Bool → List Bool → ℕ × ℕ
  | .left,.left,_,_ | .left,.pin _,_,_ | .left,.pad _,_,_ | .right,.right,_,_ | .pad _,.right,_,_ => (1,0)
  | .grid u g,.grid v h,_,a =>
    let e := eqRun w g h
    if e.1 then
      let y := eqRun w u v
      (bitNat y.1,e.2+y.2)
    else match a with
    | v::z::_ => (if v==z then 0 else q,e.2+5)
    | _ => (0,e.2)
  | .grid _ g,.pin h,_,_ | .pad g,.pad h,_,_ =>
    let e := eqRun w g h
    (bitNat e.1,e.2)
  | .grid _ _,.right,s,_ => (bitNat s,0)
  | .pin g,.grid v h,_,_ =>
    let a := eqRun w v 0
    let b := eqRun w h g
    (bitNat (a.1 && b.1),a.2+b.2+1)
  | _,_,_,_ => (0,0)

def responseTail (x : RawAction) (b : List Bool) :=
  match x with | .grid _ _ => b.tail | _ => b

def termRun (w q : ℕ) (x y : RawAction) (b : List Bool) : ℕ × ℕ :=
  let head := b.headD false
  let tail := responseTail x b
  let u := bodyRun w q x y head tail
  if rowBit x head==columnBit y then (u.1,u.2+6) else
    let v := minusW w q u.1
    (v.1,u.2+6+v.2)

def bodyPrice (w : ℕ) := 2*eqPrice w+6

private theorem bodyPrice_ge (w : ℕ) : eqPrice w≤bodyPrice w := by unfold bodyPrice; omega

theorem bodyRun_spec {w k p : ℕ} (B : Oracle) (q : ℕ) (hk : k+1<2^w) (hp : p≤2^w)
    (x y : TourAction k p) :
    let a := (rowReads x).map (answerAt B)
    let b := (bodyReads x y).map (answerAt B)
    let z := bodyRun w q (rawAction x) (rawAction y) (a.headD false) b
    z.1=inside B q x y ∧ z.2≤bodyPrice w := by
  intro a b z
  change (bodyRun w q (rawAction x) (rawAction y) (((rowReads x).map (answerAt B)).headD false)
    ((bodyReads x y).map (answerAt B))).1=inside B q x y ∧
    (bodyRun w q (rawAction x) (rawAction y) (((rowReads x).map (answerAt B)).headD false)
    ((bodyReads x y).map (answerAt B))).2≤bodyPrice w
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;>
    rcases y with _|⟨⟨⟩⟩|⟨(((v|g)|e)|⟨⟩)⟩ <;>
    simp [rawAction,bodyRun,rowReads,bodyReads,coreReads,padReads,firstReads,inside,coreEntry,
      paddedEntry,pinEntry,leftBits,firstBit,answerAt,bitNat]
  all_goals try rfl
  · have hu := i.1.isLt.trans hk
    have hg := i.2.isLt.trans hk
    have hv := v.1.isLt.trans hk
    have hh := v.2.isLt.trans hk
    have hrow : i.1.val=v.1.val ↔ i.1=v.1 := Fin.val_inj
    have hgroup : i.2.val=v.2.val ↔ i.2=v.2 := Fin.val_inj
    simp only [eqRun_spec hg hh,eqRun_spec hu hv,hgroup,hrow,mainReads,mainEntry]
    by_cases he : i.2=v.2
    · simp [he,Prod.ext_iff,bodyPrice]; omega
    · simp only [he,decide_false,Bool.false_eq_true,ite_false]
      cases hn : successorTarget (k+1) v.2 i.2 <;> simp [answerAt,bodyPrice] <;> omega
  · have hgroup : i.2.val=g.val ↔ i.2=g := Fin.val_inj
    simp [eqRun_spec (i.2.isLt.trans hk) (g.isLt.trans hk),hgroup,bodyPrice_ge]
  ·
    have hg := j.isLt.trans hk
    have hh := v.2.isLt.trans hk
    have hv := v.1.isLt.trans hk
    have hz : 0<2^w := by positivity
    have hrow : v.1.val=0 ↔ v.1=0 := by simpa only [Fin.val_zero] using (Fin.val_inj (a:=v.1) (b:=0))
    have hgroup : v.2.val=j.val ↔ v.2=j := Fin.val_inj
    simp [eqRun_spec hv hz,eqRun_spec hh hg,hrow,hgroup,Prod.ext_iff,bodyPrice]
    omega
  · have he : d.val=e.val ↔ d=e := Fin.val_inj
    simp [eqRun_spec (d.isLt.trans_le hp) (e.isLt.trans_le hp),he,bodyPrice_ge]

private theorem bitNat_le_one (b : Bool) : bitNat b≤1 := by cases b <;> decide

private theorem bodyValue (w q : ℕ) (x y : RawAction) (s : Bool) (bs : List Bool) :
    (bodyRun w q x y s bs).1≤max 1 q := by
  cases x <;> cases y <;> simp only [bodyRun]
  all_goals try exact Nat.zero_le _
  all_goals try exact le_max_left _ _
  all_goals try exact (bitNat_le_one _).trans (le_max_left _ _)
  split
  · exact (bitNat_le_one _).trans (le_max_left _ _)
  · split
    · split <;> first | exact Nat.zero_le _ | exact le_max_right _ _
    · exact Nat.zero_le _

private theorem transcriptHead {k p : ℕ} (B : Oracle) (x y : TourAction k p) :
    ((trace x y).map (answerAt B)).headD false=((rowReads x).map (answerAt B)).headD false := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;>
    rcases y with _|⟨⟨⟩⟩|⟨(((a|b)|c)|⟨⟩)⟩ <;> rfl

private theorem transcriptTail {k p : ℕ} (B : Oracle) (x y : TourAction k p) :
    responseTail (rawAction x) ((trace x y).map (answerAt B))=(bodyReads x y).map (answerAt B) := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> rfl

private theorem rowBit_eq {k p : ℕ} (B : Oracle) (x : TourAction k p) :
    rowBit (rawAction x) (((rowReads x).map (answerAt B)).headD false)=signedBit (firstBit B) x := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> rfl

private theorem columnBit_eq {k p : ℕ} (y : TourAction k p) :
    columnBit (rawAction y)=signedBit (leftBits k p) y := by
  rcases y with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> rfl

theorem termRun_spec {w k p : ℕ} (B : Oracle) (q : ℕ) (hw : 1<2^w)
    (hq : q<2^w) (hk : k+1<2^w) (hp : p≤2^w) (x y : TourAction k p) :
    (termRun w q (rawAction x) (rawAction y) ((trace x y).map (answerAt B))).1=entry B q x y ∧
    (termRun w q (rawAction x) (rawAction y) ((trace x y).map (answerAt B))).2≤bodyPrice w+6+(21*w+1) := by
  let b := bodyRun w q (rawAction x) (rawAction y) (((rowReads x).map (answerAt B)).headD false)
    ((bodyReads x y).map (answerAt B))
  have hb : b.1<2^w := (bodyValue w q _ _ _ _).trans_lt (max_lt hw hq)
  obtain ⟨hv,hc⟩ := bodyRun_spec B q hk hp x y
  change b.1=inside B q x y at hv
  change b.2≤bodyPrice w at hc
  have hcc := hc
  simp [b] at hcc
  dsimp only [termRun,entry]
  rw [transcriptHead B x y,transcriptTail B x y,rowBit_eq B x,columnBit_eq y]
  change (if signedBit (firstBit B) x == signedBit (leftBits k p) y then (b.1,b.2+6)
    else ((minusW w q b.1).1,b.2+6+(minusW w q b.1).2)).1 = _ ∧ _
  rw [minusW_spec hq hb]
  by_cases he : signedBit (firstBit B) x=signedBit (leftBits k p) y
  · simp [he,hv]; omega
  · simp [he,hv]; omega

end Patience.Orders.Query
