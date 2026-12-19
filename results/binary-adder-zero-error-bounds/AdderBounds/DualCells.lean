module

public import AdderBounds.Histogram
public import AdderBounds.Inverses

@[expose] public section

/-! # Disjoint switches: the six- and eight-sender columns of Table 2
A switched symbol collides precisely when its corresponding score bit
is zero. The other score and all auxiliary letters remain unrestricted.
-/
noncomputable section
open Finset AdderBounds.Graph AdderBounds.Graph.Config
namespace AdderBounds.Hist
abbrev Letters (A : Type) := (A ⊕ Bool) × Bool × Bool
variable {A C Y : Type}
def both (T : DualTable A C Y) (i j : A) (x : Letters A × C) : Y :=
  match x.1.1 with
  | .inl a => T a false false x.1.2.1 x.1.2.2 x.2
  | .inr false => T i true false x.1.2.1 x.1.2.2 x.2
  | .inr true => T j false true x.1.2.1 x.1.2.2 x.2

private def spent (x : Letters A) := x.1.isRight
private def hit (x : Letters A) : Bool :=
  match x.1 with
  | .inl _ => false
  | .inr false => !x.2.1
  | .inr true => !x.2.2

private lemma bit_eq {a b : Bool} : bitZ a = bitZ b ↔ a=b := by
  cases a <;> cases b <;> decide
private lemma forced {a b : Bool} (h : bitZ a = 1+bitZ b) : b=false := by
  cases a <;> cases b <;> simp [bitZ] at *

variable {T : DualTable A C Y} {i j : A}

private theorem inj (hne : i≠j) {read : Y → Seen A C} (hr : Recovers T i j read)
    (x y : Letters A × C) (e : both T i j x=both T i j y) (he : spent x.1=spent y.1) :
    x=y := by
  have er := congrArg read e
  rcases x with ⟨⟨a,f,g⟩,c⟩
  rcases y with ⟨⟨b,r,s⟩,d⟩
  rcases a with a|(_|_) <;> rcases b with b|(_|_) <;>
    simp [both,spent,hr.1,hr.2.1,hr.2.2,bit_eq,and_assoc,hne,Ne.symm hne] at er he ⊢ <;>
    exact er

variable [Fintype A] [Fintype C] [DecidableEq Y]

private theorem dual_profile (hne : i≠j) (hr : ∃ read, Recovers T i j read)
    (hi : ∀ b c, T i true false false b c=T i false false true b c)
    (hj : ∀ b c, T j false true b false c=T j false false b true c)
    {a b : ℕ} (hn : (Fintype.card A + 2) * (2*2) * Fintype.card C = a + 2*b)
    (hc : (univ.filter fun v : Letters A => spent v=true ∧ hit v=true).card * Fintype.card C=b) :
    profile univ (both T i j) a b 0 0 := by
  obtain ⟨read,hr⟩ := hr
  refine paired (fun x => spent x.1) (fun x => hit x.1=true)
    (fun x _ y _ => inj hne hr x y) ?_ ?_ ?_
  · rintro ⟨⟨p,r,s⟩,c⟩ _ hp
    rcases p with p|(_|_)
    · contradiction
    · constructor
      · intro e
        have h : r=false := by simpa [hit] using e
        subst r
        exact ⟨((.inl i,true,s),c),mem_univ _,rfl,(hi s c).symm⟩
      · rintro ⟨⟨⟨p,u,v⟩,z⟩,_,hk,e⟩
        rcases p with p|p
        · have er := congrArg read e
          simp only [both,hr.1,hr.2.1,Prod.mk.injEq] at er
          simp [hit,forced er.2.1]
        · contradiction
    · constructor
      · intro e
        have h : s=false := by simpa [hit] using e
        subst s
        exact ⟨((.inl j,r,true),c),mem_univ _,rfl,(hj r c).symm⟩
      · rintro ⟨⟨⟨p,u,v⟩,z⟩,_,hk,e⟩
        rcases p with p|p
        · have er := congrArg read e
          simp only [both,hr.1,hr.2.2,Prod.mk.injEq] at er
          simp [hit,forced er.2.2.1]
        · contradiction
  · simpa only [card_univ,Letters,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]
      using hn
  · rw [← univ_product_univ,filter_product_left
        (fun v : Letters A => spent v=true ∧ hit v=true),card_product,card_univ]
    exact hc

theorem six_cells : counts univ (both out6 0 3) 256 64 0 0 384 := by
  apply cells _ (by decide)
  apply dual_profile (by decide) six_short <;> decide +kernel

theorem eight_cells : counts univ (both out8 0 7) 8192 1024 0 0 10240 := by
  apply cells _ (by decide)
  apply dual_profile (by decide) eight_short
  · intro b c; ext k
    have ha : ∀ i, (a8 0 true false i).val = 1 := by decide
    have hz : ∀ i, (a8 0 false false i).val = 0 := by decide
    have hc : ∀ i, (c8 false i).val = 0 ∧ (c8 true i).val = 1 := by decide
    simp [out8,ha k,hz k,(hc k).1,(hc k).2]
    omega
  · intro b c; ext k
    have h : ∀ i, (a8 7 false true i).val + (g8 false i).val =
        (a8 7 false false i).val + (g8 true i).val := by decide
    simp only [out8]
    specialize h k
    omega
  · norm_num [Free8,Fintype.card_prod]
  · exact (by decide +kernel)
end AdderBounds.Hist
