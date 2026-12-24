module
public import Patience.EqualizerBorder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith

/-! # Reciprocal certificates for minimum-sum voting rules
Votes are actual Boolean ballots. Any competing representation may use a
different real quota, not just the majority quota used by the witness. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
variable {ι : Type*} [Fintype ι]

@[expose] public def yesWeight (w : ι → ℤ) (u : ι → Bool) : ℤ := ∑ i, if u i then w i else 0
@[expose] public def score (w : ι → ℤ) (u : ι → Bool) : ℤ := 2*yesWeight w u - ∑ i, w i
@[expose] public def wins (w : ι → ℤ) (u : ι → Bool) : Prop := 0 < score w u
@[expose] public def quotaRep (R : (ι → Bool) → Prop) (w : ι → ℤ) (q : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ u, R u ↔ q ≤ (yesWeight w u : ℝ)
@[expose] public def pivotal (R : (ι → Bool) → Prop) (j : ι) : Prop :=
  ∃ u v, u j=true ∧ v j=false ∧ (∀ k, k ≠ j → u k=v k) ∧ R u ∧ ¬R v
@[expose] public def rowBits (D : Matrix ι ι ℤ) (i j : ι) : Bool := decide (D i j=1)

public theorem complement_yes (w : ι → ℤ) (u : ι → Bool) :
    yesWeight w (fun i => !(u i)) = (∑ i,w i)-yesWeight w u := by
  rw [yesWeight,yesWeight,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases u i <;> simp

public theorem score_rowBits (D : Matrix ι ι ℤ) (hd : ∀ i j, D i j=1 ∨ D i j= -1)
    (w : ι → ℤ) (i : ι) : score w (rowBits D i) = (D *ᵥ w) i := by
  simp only [score,yesWeight,Finset.mul_sum,← Finset.sum_sub_distrib,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rcases hd i j with hh|hh <;> simp [rowBits,hh]
  ring

private theorem flip_score [DecidableEq ι] (w : ι → ℤ) (u : ι → Bool) (j : ι) (hu : u j=true) :
    score w (Function.update u j false) = score w u - 2*w j := by
  let old (i : ι) := if u i then w i else 0
  let new (i : ι) := if Function.update u j false i then w i else 0
  have he : (∑ i ∈ Finset.univ.erase j, new i)=(∑ i ∈ Finset.univ.erase j,old i) :=
    Finset.sum_congr rfl fun i hi => by simp [new,old,Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  unfold score
  change 2*(∑ i,new i)-_ = 2*(∑ i,old i)-_-_
  rw [← Finset.sum_erase_add _ new (Finset.mem_univ j),← Finset.sum_erase_add _ old (Finset.mem_univ j),he]
  simp [new,old,hu]; ring

public theorem score_no_tie [Nonempty ι] (D : Matrix ι ι ℤ) (hd : ∀ i j, D i j=1 ∨ D i j= -1)
    (Y : ι → ℤ) (hY : D *ᵥ Y = 1) (u : ι → Bool) : score Y u ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := (score_rowBits D hd Y i).trans (congrFun hY i)
  change 2*yesWeight Y (rowBits D i) - (∑ j,Y j) = 1 at he
  unfold score; omega

public theorem self_dual [Nonempty ι] (D : Matrix ι ι ℤ) (hd : ∀ i j, D i j=1 ∨ D i j= -1)
    (Y : ι → ℤ) (hY : D *ᵥ Y = 1) (u : ι → Bool) : wins Y u ↔ ¬ wins Y (fun i => !(u i)) := by
  have h := score_no_tie D hd Y hY u
  unfold wins score at *; rw [complement_yes]; omega

public theorem monotone_wins (w : ι → ℤ) (hw : ∀ i, 0≤w i)
    (u v : ι → Bool) (h : ∀ i, u i=true → v i=true) : wins w u → wins w v := by
  have le : yesWeight w u ≤ yesWeight w v := by
    apply Finset.sum_le_sum
    intro i _
    cases e : u i with
    | true => simp [h i e]
    | false => cases v i <;> simp [hw]
  unfold wins score; omega

/-- The majority quota as an arbitrary real cut. Absence of ties relates
the weak quota convention to the strict majority convention. -/
public theorem own_quota [Nonempty ι] (D : Matrix ι ι ℤ) (hd : ∀ i j, D i j=1 ∨ D i j= -1)
    (Y : ι → ℤ) (hy : ∀ i, 0≤Y i) (hY : D *ᵥ Y=1) :
    quotaRep (wins Y) Y ((((∑ i,Y i):ℤ):ℝ)/2) := by
  refine ⟨hy,fun u => ?_⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have he := score_no_tie D hd Y hY u
  unfold wins score at *
  constructor
  · intro hh; exact_mod_cast (show (∑ i,Y i) ≤ yesWeight Y u *2 by omega)
  · intro hh; have hh' : (∑ i,Y i) ≤ yesWeight Y u*2 := by exact_mod_cast hh
    omega

/-- The opposing positive strategy guarantees that each column of the
sign matrix contains a winning vote in that coordinate. -/
public theorem all_pivotal [DecidableEq ι] (D : Matrix ι ι ℤ)
    (hd : ∀ i j, D i j=1 ∨ D i j= -1) (X Y : ι → ℤ) (hx : ∀ i, 0≤X i) (hy : ∀ i, 0<Y i)
    (hX : X ᵥ* D=1) (hY : D *ᵥ Y=1) (j : ι) : pivotal (wins Y) j := by
  obtain ⟨i,hij⟩ : ∃ i, D i j=1 := by
    by_contra! hn
    have hh := congrFun hX j
    have hle : (X ᵥ* D) j ≤ 0 := Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hx i) (by change D i j ≤ 0; rw [(hd i j).resolve_left (hn i)]; norm_num)
    rw [hh] at hle; norm_num at hle
  let u := rowBits D i
  have hu : u j=true := by simp [u,rowBits,hij]
  have he : score Y u=1 := (score_rowBits D hd Y i).trans (congrFun hY i)
  refine ⟨u,Function.update u j false,hu,by simp, fun k h => (Function.update_of_ne h ..).symm,?_,?_⟩
  · change 0 < score Y u; omega
  · change ¬0 < score Y (Function.update u j false); rw [flip_score Y u j hu,he]; have := hy j; omega

/-- All competing representations satisfy the same unit row inequalities,
even if their quota differs. -/
public theorem represented_margin [Nonempty ι] (D : Matrix ι ι ℤ)
    (hd : ∀ i j, D i j=1 ∨ D i j= -1) (Y : ι → ℤ) (hY : D *ᵥ Y=1)
    {w : ι → ℤ} {Q : ℝ} (h : quotaRep (wins Y) w Q) (i : ι) : 1 ≤ (D *ᵥ w) i := by
  let u := rowBits D i
  have h₁ : wins Y u := by change 0 < score Y u; rw [score_rowBits D hd,hY]; exact zero_lt_one
  have h₂ := (self_dual D hd Y hY u).mp h₁
  have ha := (h.2 u).mp h₁
  have hb := lt_of_not_ge (fun hu => h₂ ((h.2 _).mpr hu))
  have hlt := hb.trans_le ha
  rw [complement_yes] at hlt
  have hi : (∑ j,w j)-yesWeight w u < yesWeight w u := by exact_mod_cast hlt
  rw [← score_rowBits D hd]; change 1 ≤ 2*yesWeight w u-(∑ j,w j); omega

/-- The dual certificate shows minimality and forces equality in every
winning-row constraint at the minimum. Nonzero determinant then fixes w. -/
public theorem minimum_unique [Nonempty ι] [DecidableEq ι] (D : Matrix ι ι ℤ)
    (hd : ∀ i j, D i j=1 ∨ D i j= -1) (hdet : D.det ≠ 0)
    (X Y : ι → ℤ) (hx : ∀ i, 0<X i) (hX : X ᵥ* D=1) (hY : D *ᵥ Y=1)
    {w : ι → ℤ} {Q : ℝ} (h : quotaRep (wins Y) w Q) :
    (∑ i, Y i) ≤ ∑ i, w i ∧ ((∑ i,w i) = ∑ i,Y i → w=Y) := by
  have hw := represented_margin D hd Y hY h
  have mass (t : ι → ℤ) : X ⬝ᵥ (D *ᵥ t)=∑ i,t i := by rw [dotProduct_mulVec,hX,one_dotProduct]
  have xy := mass Y
  rw [hY,dotProduct_one] at xy
  have sum : (∑ i, X i) ≤ X ⬝ᵥ (D *ᵥ w) :=
    Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (hw i) (hx i).le
  refine ⟨xy ▸ sum.trans_eq (mass w),?_⟩
  intro heq
  have z : D *ᵥ w = 1 := by
    funext i
    by_contra! hn
    have hs : (∑ i,X i) < X ⬝ᵥ (D *ᵥ w) := by
      apply Finset.sum_lt_sum
      · intro j _; simpa using mul_le_mul_of_nonneg_left (hw j) (hx j).le
      · exact ⟨i,Finset.mem_univ _,by simpa using mul_lt_mul_of_pos_left (lt_of_le_of_ne (hw i) (Ne.symm hn)) (hx i)⟩
    rw [mass,heq,← xy] at hs; exact hs.false
  have eq : D *ᵥ w = D *ᵥ Y := z.trans hY.symm
  have hm := congrArg (D.adjugate.mulVec) eq
  rw [mulVec_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at hm
  funext i; exact mul_left_cancel₀ hdet (congrFun hm i)

end Patience.Voting
