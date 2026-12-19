module

public import AdderBounds.Channel
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Opposite-order coupling on arbitrary finite alphabets
A history is represented by a full word, with invariance under changes to all
letters outside the history. A test against the law may be any real function.
-/
noncomputable section
open Function Finset
namespace AdderBounds
variable {n : ℕ} {α β : Type} [Fintype α] [Fintype β]

/-- The forward and reverse kernels in §2. All versions, including those at
zero-probability histories, are normalized. -/
structure Sources (n : ℕ) (α β : Type) [Fintype α] [Fintype β] where
  p : Fin n → Word n α → α → ℝ
  q : Fin n → Word n β → β → ℝ
  p_nonneg : ∀ i x a, 0 ≤ p i x a
  q_nonneg : ∀ i y b, 0 ≤ q i y b
  sum_p : ∀ i x, ∑ a, p i x a = 1
  sum_q : ∀ i y, ∑ b, q i y b = 1
  past : ∀ i x j a, i ≤ j → p i (update x j a) = p i x
  future : ∀ i y j b, j ≤ i → q i (update y j b) = q i y

structure Coupling (D : Sources n α β) where
  g : Fin n → Word n α → Word n β → α → β → ℝ
  nonneg : ∀ i x y a b, 0 ≤ g i x y a b
  row : ∀ i x y a, ∑ b, g i x y a b = D.p i x a
  col : ∀ i x y b, ∑ a, g i x y a b = D.q i y b
  past : ∀ i x y j a, i ≤ j → g i (update x j a) y = g i x y
  future : ∀ i x y j b, j ≤ i → g i x (update y j b) = g i x y

namespace Sources
variable (D : Sources n α β)
def xMass (x : Word n α) := ∏ i, D.p i x (x i)
def yMass (y : Word n β) := ∏ i, D.q i y (y i)
end Sources

namespace Coupling
variable {D : Sources n α β} (C : Coupling D)
def joint (x : Word n α) (y : Word n β) := ∏ i, C.g i x y (x i) (y i)

/-- A test may also depend on the current pair of letters. -/
structure AtCut (i : Fin n) (f : Word n α → Word n β → ℝ) : Prop where
  left : ∀ x y j a, i < j → f (update x j a) y = f x y
  right : ∀ x y j b, j < i → f x (update y j b) = f x y

def meanAt (i : Fin n) (f : Word n α → Word n β → ℝ) (x : Word n α) (y : Word n β) :=
  ∑ a, ∑ b, C.g i x y a b * f (update x i a) (update y i b)

/-- The comparison coupling has exactly the same two conditional marginals. -/
def independent (S : Sources n α β) : Coupling S where
  g i x y a b := S.p i x a * S.q i y b
  nonneg i x y a b := mul_nonneg (S.p_nonneg i x a) (S.q_nonneg i y b)
  row i x y a := by rw [← mul_sum, S.sum_q, mul_one]
  col i x y b := by rw [← sum_mul, S.sum_p, one_mul]
  past i x y j a h := by rw [S.past i x j a h]
  future i x y j b h := by rw [S.future i y j b h]

theorem independent_joint (x : Word n α) (y : Word n β) :
    (independent D).joint x y = D.xMass x * D.yMass y := by
  simp only [joint, independent, Sources.xMass, Sources.yMass, prod_mul_distrib]

theorem joint_nonneg (x : Word n α) (y : Word n β) : 0 ≤ C.joint x y :=
  prod_nonneg fun i _ => C.nonneg i x y _ _

/-- Swap the current letter with an extra free choice. -/
private def exchange (i : Fin n) : Word n α × α ≃ Word n α × α where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

private lemma line_sum (i : Fin n) (f : Word n α → ℝ) :
    ∑ x, ∑ a, f (update x i a) = Fintype.card α * ∑ x, f x := by
  have hs := (exchange (α:=α) i).sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  simpa only [exchange, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul, mul_sum] using hs

variable [Nonempty α] [Nonempty β]

private lemma line_congr (i : Fin n) (f g : Word n α → ℝ)
    (hfg : ∀ x, (∑ a, f (update x i a)) = ∑ a, g (update x i a)) :
    ∑ x, f x = ∑ x, g x := by
  apply mul_left_cancel₀ (ne_of_gt (Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=α))))
  rw [← line_sum i, ← line_sum i]
  exact Fintype.sum_congr _ _ hfg

private def dummy (T : Type) [Fintype T] : ℝ := (Fintype.card T : ℝ)⁻¹

private lemma dummy_sum (r : ℝ) : (∑ _ : α, r * dummy α) = r := by
  have hp : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_assoc, dummy, inv_mul_cancel₀ hp, mul_one]

/-- [l,h) is the block whose original couplings have not yet been summed.
Missing letters carry an auxiliary uniform factor, keeping a fixed domain. -/
private def factor (l h : ℕ) (x : Word n α) (y : Word n β) (j : Fin n) : ℝ :=
  if j.val < l then D.p j x (x j) * dummy β
  else if j.val < h then C.g j x y (x j) (y j)
  else D.q j y (y j) * dummy α

private def window (l h : ℕ) (x : Word n α) (y : Word n β) :=
  ∏ j, C.factor l h x y j

omit [Nonempty α] [Nonempty β] in
private lemma window_full (x : Word n α) (y : Word n β) :
    C.window 0 n x y = C.joint x y := by
  simp [window, factor, joint]

omit [Nonempty β] in
private lemma slideX (i : Fin n) (x : Word n α) (y : Word n β) :
    (∑ a, C.window 0 (i.val+1) (update x i a) y) =
      ∑ a, C.window 0 i.val (update x i a) y := by
  let R := ∏ j ∈ univ.erase i, C.factor 0 i.val x y j
  have other (a : α) (k : ℕ) (hl : i.val ≤ k) (hu : k ≤ i.val+1) :
      (∏ j ∈ univ.erase i, C.factor 0 k (update x i a) y j) = R := by
    refine prod_congr rfl ?_
    intro j hj
    have ne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne ne with hj | hj
    · simp [factor, show j.val < k by omega, show j.val < i.val by omega,
        C.past j x y i a hj.le, update_of_ne ne]
    · simp [factor, show ¬j.val < k by omega, show ¬j.val < i.val by omega]
  have hi (a : α) :
      C.window 0 (i.val+1) (update x i a) y = C.g i x y a (y i) * R := by
    unfold window
    rw [← mul_prod_erase _ _ (mem_univ i), other a _ (by omega) le_rfl]
    simp [factor, C.past]
  have lo (a : α) :
      C.window 0 i.val (update x i a) y = D.q i y (y i) * dummy α * R := by
    unfold window
    rw [← mul_prod_erase _ _ (mem_univ i), other a _ le_rfl (by omega)]
    simp [factor]
  simp_rw [hi, lo]
  rw [← sum_mul, ← sum_mul, C.col, dummy_sum]

omit [Nonempty α] in
private lemma slideY (i : Fin n) (h : ℕ) (hi : i.val < h) (x : Word n α) (y : Word n β) :
    (∑ b, C.window i.val h x (update y i b)) =
      ∑ b, C.window (i.val+1) h x (update y i b) := by
  let R := ∏ j ∈ univ.erase i, C.factor i.val h x y j
  have other (b : β) (k : ℕ) (hl : i.val ≤ k) (hu : k ≤ i.val+1) :
      (∏ j ∈ univ.erase i, C.factor k h x (update y i b) j) = R := by
    refine prod_congr rfl ?_
    intro j hj
    have ne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne ne with hj | hj
    · simp [factor, show j.val < k by omega, show j.val < i.val by omega]
    · simp [factor, show ¬j.val < k by omega, show ¬j.val < i.val by omega,
        C.future j x y i b hj.le, D.future j y i b hj.le, update_of_ne ne]
  have lo (b : β) :
      C.window i.val h x (update y i b) = C.g i x y (x i) b * R := by
    unfold window
    rw [← mul_prod_erase _ _ (mem_univ i), other b _ le_rfl (by omega)]
    simp [factor, hi, C.future]
  have up (b : β) :
      C.window (i.val+1) h x (update y i b) = D.p i x (x i) * dummy β * R := by
    unfold window
    rw [← mul_prod_erase _ _ (mem_univ i), other b _ (by omega) le_rfl]
    simp [factor]
  simp_rw [lo, up]
  rw [← sum_mul, ← sum_mul, C.row, dummy_sum]

omit [Nonempty β] in
private lemma trimX (k : ℕ) (hk : k ≤ n) (y : Word n β) (f : Word n α → ℝ)
    (hf : ∀ x (j : Fin n) a, k ≤ j.val → f (update x j a) = f x) :
    (∑ x, C.joint x y * f x) = ∑ x, C.window 0 k x y * f x := by
  have step (m : ℕ) (hm : k ≤ m) (hn : m ≤ n) :
      (∑ x, C.window 0 m x y * f x) = ∑ x, C.window 0 k x y * f x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      apply Eq.trans _ (ih (by omega))
      let i : Fin n := ⟨m, hn⟩
      apply line_congr i
      intro x
      simp_rw [hf x i _ hm]
      rw [← sum_mul, ← sum_mul, C.slideX i x y]
  simpa only [window_full] using step n hk le_rfl

omit [Nonempty α] in
private lemma trimY (l h : ℕ) (hl : l ≤ h) (hh : h ≤ n) (x : Word n α)
    (f : Word n β → ℝ) (hf : ∀ y (j : Fin n) b, j.val < l → f (update y j b) = f y) :
    (∑ y, C.window 0 h x y * f y) = ∑ y, C.window l h x y * f y := by
  have step (m : ℕ) (hm : m ≤ l) :
      (∑ y, C.window 0 h x y * f y) = ∑ y, C.window m h x y * f y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      apply Eq.trans (ih (by omega))
      let i : Fin n := ⟨m, by omega⟩
      apply line_congr i
      intro y
      simp_rw [hf y i _ hm]
      rw [← sum_mul, ← sum_mul]
      exact congrArg (· * f y) (C.slideY i h (by dsimp [i]; omega) x y)
  exact step l le_rfl

omit [Nonempty β] in
private lemma all_dummy :
    (∑ _ : Word n α, ∏ _ : Fin n, dummy α) = (1:ℝ) := by
  have hs : (∑ _ : α, dummy α) = 1 := by simpa using dummy_sum (α:=α) 1
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => α) (fun _ _ => dummy α)]
  simp [hs]

omit [Nonempty α] in
theorem row_mass (x : Word n α) : ∑ y, C.joint x y = D.xMass x := by
  have hs := C.trimY n n le_rfl le_rfl x (fun _ => 1) (by intros; rfl)
  simp only [window_full, mul_one] at hs
  rw [hs]
  have he (y : Word n β) :
      C.window n n x y = D.xMass x * ∏ _ : Fin n, dummy β := by
    simp [window, factor, prod_mul_distrib, Sources.xMass]
  simp_rw [he]
  rw [← mul_sum, all_dummy, mul_one]

omit [Nonempty β] in
theorem col_mass (y : Word n β) : ∑ x, C.joint x y = D.yMass y := by
  have hs := C.trimX 0 (Nat.zero_le n) y (fun _ => 1) (by intros; rfl)
  simp only [mul_one] at hs
  rw [hs]
  have he (x : Word n α) :
      C.window 0 0 x y = D.yMass y * ∏ _ : Fin n, dummy α := by
    simp [window, factor, prod_mul_distrib, Sources.yMass]
  simp_rw [he]
  rw [← mul_sum, all_dummy, mul_one]

/- A singleton reverse alphabet proves normalization without assuming
that the product of the forward kernels has total mass one. -/
omit [Nonempty β] in
theorem x_total (S : Sources n α β) : ∑ x, S.xMass x = 1 := by
  let T : Sources n α Unit :=
    ⟨S.p, fun _ _ _ => 1, S.p_nonneg, by intros; exact zero_le_one,
      S.sum_p, by simp, S.past, by intros; rfl⟩
  have e := (independent T).col_mass (fun _ => ())
  simp only [independent_joint] at e
  simpa [T, Sources.yMass, Sources.xMass] using e

theorem total_mass : ∑ x, ∑ y, C.joint x y = 1 := by
  simp_rw [C.row_mass]
  exact x_total D

theorem y_total (S : Sources n α β) : ∑ y, S.yMass y = 1 := by
  have hs := (independent S).total_mass
  rw [sum_comm] at hs
  simpa only [col_mass] using hs

private lemma trimCut (i : Fin n) (f : Word n α → Word n β → ℝ) (hf : AtCut i f) :
    (∑ x, ∑ y, C.joint x y * f x y) =
      ∑ x, ∑ y, C.window i.val (i.val+1) x y * f x y := by
  calc
    _ = ∑ x, ∑ y, C.window 0 (i.val+1) x y * f x y := by
      rw [sum_comm, sum_comm (f:=fun x y => C.window 0 (i.val+1) x y * f x y)]
      exact Fintype.sum_congr _ _ fun y => C.trimX _ i.isLt y (fun x => f x y)
        (fun x j a h => hf.left x y j a h)
    _ = _ := Fintype.sum_congr _ _ fun x => C.trimY _ _ (by omega) i.isLt x (f x)
      (fun y j b h => hf.right x y j b h)

omit [Nonempty α] [Nonempty β] in
private lemma mean_cut (i : Fin n) (f : Word n α → Word n β → ℝ) (hf : AtCut i f) :
    AtCut i (C.meanAt i f) := by
  constructor
  · intro x y j a h
    simp only [meanAt, C.past i x y j a h.le, update_comm (β:=fun _ => α) h.ne' a, hf.left _ _ j a h]
  · intro x y j b h
    simp only [meanAt, C.future i x y j b h.le, update_comm (β:=fun _ => β) h.ne b, hf.right _ _ j b h]

/- Common weight of histories after fixing a single pair; depends on D only. -/
private def history (S : Sources n α β) (i : Fin n) (x : Word n α) (y : Word n β) :=
  ∏ j ∈ univ.erase i, if j < i then S.p j x (x j) * dummy β
                                  else S.q j y (y j) * dummy α

omit [Nonempty α] [Nonempty β] in
private lemma window_split (i : Fin n) (x : Word n α) (y : Word n β) (a : α) (b : β) :
    C.window i.val (i.val + 1) (update x i a) (update y i b) =
      history D i x y * C.g i x y a b := by
  unfold window history
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    have ne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne ne with hj | hj
    · simp [factor, hj, show j.val < i.val by omega, D.past j x i a hj.le, update_of_ne ne]
    · simp [factor, hj.not_gt, show ¬j.val < i.val by omega,
        show ¬j.val < i.val + 1 by omega, D.future j y i b hj.le, update_of_ne ne]
  · simp [factor, C.past, C.future]

omit [Nonempty α] [Nonempty β] in
private lemma resample (i : Fin n) (x : Word n α) (y : Word n β)
    (f : Word n α → Word n β → ℝ) :
    (∑ a, ∑ b, C.window i.val (i.val+1) (update x i a) (update y i b) *
      f (update x i a) (update y i b)) =
    ∑ a, ∑ b, (independent D).window i.val (i.val+1) (update x i a) (update y i b) *
      C.meanAt i f (update x i a) (update y i b) := by
  have step (a : α) (b : β) : C.meanAt i f (update x i a) (update y i b) =
      C.meanAt i f x y := by simp [meanAt, C.past, C.future]
  simp_rw [window_split, step]
  have total : ∑ a, ∑ b, (independent D).g i x y a b = 1 := by
    simp_rw [row, D.sum_p]
  calc
    _ = history D i x y * C.meanAt i f x y := by simp only [meanAt, mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [← sum_mul, ← mul_sum]
      rw [total, mul_one]

/-- Lemma 4. This expectation identity for every test depending only on
X≤i and Y≥i gives both independence of the two histories and the specified
conditional law at every positive-mass cut, with no null-event division. -/
theorem cut_law (i : Fin n) (f : Word n α → Word n β → ℝ) (hf : AtCut i f) :
    ∑ x, ∑ y, C.joint x y * f x y =
    ∑ x, ∑ y, D.xMass x * D.yMass y * C.meanAt i f x y := by
  simp_rw [← independent_joint]
  rw [C.trimCut i f hf, (independent D).trimCut i _ (C.mean_cut i f hf)]
  apply line_congr i
  intro x
  rw [sum_comm, sum_comm (f:=fun a y =>
    (independent D).window i.val (i.val+1) (update x i a) y *
      C.meanAt i f (update x i a) y)]
  apply line_congr i
  intro y
  rw [sum_comm, sum_comm (f:=fun b a =>
    (independent D).window i.val (i.val+1) (update x i a) (update y i b) *
      C.meanAt i f (update x i a) (update y i b))]
  exact C.resample i x y f

/-- Local additive functionals integrate against independent histories. -/
theorem cut_sum (f : Fin n → Word n α → Word n β → ℝ)
    (hf : ∀ i, AtCut i (f i)) :
    ∑ x, ∑ y, C.joint x y * (∑ i, f i x y) =
    ∑ i, ∑ x, ∑ y, D.xMass x * D.yMass y * C.meanAt i (f i) x y := by
  simp_rw [← C.cut_law _ _ (hf _), mul_sum]
  rw [sum_comm (f:=fun i x => ∑ y, C.joint x y * f i x y)]
  exact Fintype.sum_congr _ _ fun _ => sum_comm

omit [Nonempty α] [Nonempty β] in
private lemma weighted_log (x : Word n α) (y : Word n β) :
    C.joint x y * (-Real.logb 2 (C.joint x y)) =
    C.joint x y * ∑ i, -Real.logb 2 (C.g i x y (x i) (y i)) := by
  by_cases h : C.joint x y = 0
  · simp [h]
  · unfold joint at *
    rw [Real.logb_prod _ _ (prod_ne_zero_iff.mp h), sum_neg_distrib]

/-- Formula (2); only nonzero product masses require taking a logarithm. -/
theorem entropy_identity :
    ∑ x, ∑ y, C.joint x y * (-Real.logb 2 (C.joint x y)) =
    ∑ i, ∑ x, ∑ y, D.xMass x * D.yMass y *
      (∑ a, ∑ b, C.g i x y a b * (-Real.logb 2 (C.g i x y a b))) := by
  let f := fun (i : Fin n) (x : Word n α) (y : Word n β) =>
    -Real.logb 2 (C.g i x y (x i) (y i))
  have hf (i : Fin n) : AtCut i (f i) := by
    constructor
    · intro x y j a h
      simp [f, C.past i x y j a h.le, update_of_ne h.ne]
    · intro x y j b h
      simp [f, C.future i x y j b h.le, update_of_ne h.ne']
  simp_rw [C.weighted_log]
  simpa [f, meanAt, C.past, C.future] using C.cut_sum f hf

end Coupling
end AdderBounds
