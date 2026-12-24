module
public import Patience.OrdersCostShape

/-! # Decode the six physical action variants using bounded binary arithmetic
The rectangular query sees integer addresses rather than preformatted sum
types. These labels expose exactly the same physical indices as actionIndex. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary TourOracle TourBorder

inductive RawAction where
  | outside
  | left
  | grid (row group : ℕ)
  | pin (group : ℕ)
  | pad (index : ℕ)
  | right
deriving Inhabited, Repr, BEq

def rawAction {k p : ℕ} : TourAction k p → RawAction
  | none => .outside
  | some (.inl _) => .left
  | some (.inr (.inl (.inl (.inl (x,g))))) => .grid x g
  | some (.inr (.inl (.inl (.inr g)))) => .pin g
  | some (.inr (.inl (.inr a))) => .pad a
  | some (.inr (.inr _)) => .right

def rawCode (r p : ℕ) : RawAction → ℕ
  | .outside => 0
  | .left => 1
  | .grid x g => 2+(x*r+g)
  | .pin g => 2+r*r+g
  | .pad i => 2+r*r+r+i
  | .right => 2+r*r+r+p

theorem rawCode_eq (k p : ℕ) (x : TourAction k p) :
    rawCode (k+1) p (rawAction x)=(actionIndex k p x).val := by
  rcases x with _|⟨⟨⟩⟩|⟨(((⟨i,g⟩|j)|d)|⟨⟩)⟩
  all_goals simp [actionIndex,auxIndex,paddedIndex,pinnedIndex,rawAction,rawCode,indexUnit,add_assoc,add_comm,add_left_comm]
  all_goals ring

def label (r p i : ℕ) : RawAction :=
  if i=0 then .outside else if i=1 then .left else
    let s := i-2
    if s<r*r then .grid (s/r) (s%r) else
      let t := s-r*r
      if t<r then .pin t else
        let a := t-r
        if a<p then .pad a else .right

theorem label_code (k p : ℕ) (x : TourAction k p) :
    label (k+1) p (rawCode (k+1) p (rawAction x))=rawAction x := by
  rcases x with _|⟨⟨⟩⟩|⟨(((⟨i,g⟩|j)|d)|⟨⟩)⟩
  · rfl
  · rfl
  · have hs : i.val*(k+1)+g.val<(k+1)*(k+1) := by
      have hi := Nat.mul_le_mul_right (k+1) i.isLt
      rw [Nat.succ_mul] at hi
      have hg := g.isLt
      omega
    have he : (i.val*(k+1)+g.val)/(k+1)=i.val := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega)]
      simp [Nat.div_eq_of_lt g.isLt]
    have hm : (i.val*(k+1)+g.val)%(k+1)=g.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt g.isLt]
    dsimp only [label,rawCode,rawAction]
    have hx : 2+(i.val*(k+1)+g.val)-2=i.val*(k+1)+g.val := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),hx,ite_eq_left hs,he,hm]
  · dsimp only [label,rawCode,rawAction]
    have hx : 2+(k+1)*(k+1)+j.val-2=(k+1)*(k+1)+j.val := by omega
    have hy : ((k+1)*(k+1)+j.val)-(k+1)*(k+1)=j.val := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),hx,ite_eq_right (by omega),hy,ite_eq_left j.isLt]
  · dsimp only [label,rawCode,rawAction]
    have hx : 2+(k+1)*(k+1)+(k+1)+d.val-2=(k+1)*(k+1)+(k+1)+d.val := by omega
    have hy : ((k+1)*(k+1)+(k+1)+d.val)-(k+1)*(k+1)=(k+1)+d.val := by omega
    have hz : (k+1)+d.val-(k+1)=d.val := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),hx,ite_eq_right (by omega),hy,ite_eq_right (by omega),hz,ite_eq_left d.isLt]
  · dsimp only [label,rawCode,rawAction]
    have hx : 2+(k+1)*(k+1)+(k+1)+p-2=(k+1)*(k+1)+(k+1)+p := by omega
    have hy : ((k+1)*(k+1)+(k+1)+p)-(k+1)*(k+1)=(k+1)+p := by omega
    have hz : (k+1)+p-(k+1)=p := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),hx,ite_eq_right (by omega),hy,ite_eq_right (by omega),hz,ite_eq_right (Nat.lt_irrefl _)]

def labelRun (w r rr p i : ℕ) : RawAction × ℕ :=
  let o := conditional w 0 i
  if o.1.2 then (.outside,o.2) else
    let l := conditional w 1 i
    if l.1.2 then (.left,o.2+l.2) else
      let d := minusW w i 2
      let c := conditional w d.1 rr
      if !c.1.2 then
        let v := pairAddress w d.1 r
        (.grid v.1.1 v.1.2,o.2+l.2+d.2+c.2+v.2+1)
      else
        let h := conditional w c.1.1 r
        if !h.1.2 then (.pin c.1.1,o.2+l.2+d.2+c.2+h.2+2) else
          let t := conditional w h.1.1 p
          (if !t.1.2 then .pad h.1.1 else .right,o.2+l.2+d.2+c.2+h.2+t.2+3)

def labelPrice (w : ℕ) := 5*(17*w+1)+(21*w+1)+D w+3

theorem labelRun_spec (w r p i : ℕ) (hr0 : 0<r) (hr : r<2^w) (hp : p<2^w)
    (hi : i<2^w) (hs : r*r<2^w) (hw : 2<2^w) :
    (labelRun w r (r*r) p i).1=label r p i ∧ (labelRun w r (r*r) p i).2≤labelPrice w := by
  have hdit : i-2<2^w := by omega
  have hds : i-2-r*r<2^w := by omega
  have hdt : i-2-r*r-r<2^w := by omega
  unfold labelRun label labelPrice
  simp only [conditional_spec (show 0<2^w by omega) hi,conditional_spec (show 1<2^w by omega) hi,
    minusW_spec hi hw,conditional_spec hdit hs]
  by_cases h0 : i=0
  · simp [h0]
    omega
  have ho : ¬ i≤0 := by omega
  simp only [ho,decide_false,Bool.false_eq_true,ite_false,h0]
  by_cases h1 : i=1
  · simp [h1]
    omega
  have hl : ¬ i≤1 := by omega
  simp only [hl,decide_false,Bool.false_eq_true,ite_false,h1]
  by_cases hc : i-2<r*r
  · have hn : ¬ (r*r ≤ i - 2) := by omega
    simp only [hn,hc,decide_false,Bool.not_false,ite_true,pairAddress_spec hdit hr0 hr,true_and]
    unfold D
    omega
  · have hn : r*r≤(i-2) := by omega
    simp only [hn,hc,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,conditional_spec hds hr]
    by_cases he : i-2-r*r<r
    · have hne : ¬ (r ≤ i - 2-r*r) := by omega
      simp [he,hne]
      omega
    · have hne : r≤(i-2-r*r) := by omega
      simp only [he,hne,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,conditional_spec hdt hp]
      by_cases ht : i-2-r*r-r<p
      · have hnt : ¬ (p ≤ i - 2-r*r-r) := by omega
        simp [ht,hnt]
        omega
      · have hnt : p≤(i-2-r*r-r) := by omega
        simp [ht,hnt]
        omega

end Patience.Orders.Query
