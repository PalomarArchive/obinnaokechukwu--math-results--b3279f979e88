module

public import WienerOrientations.Routes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Sum the matched endpoint comparisons; all other decreases cost at most (4mMr+r²)(r+1). -/
namespace WienerOrientations.Routes

noncomputable section
open scoped Classical
open Finset
variable {V E : Type*} (P : Plan V E) (M : ℕ) (F D : Digraph V)

def chosen := ∀ x y, F.Adj x y ↔ ∃ e, P.tail e = x ∧ P.head e = y

def cost (e : E) : ℕ :=
  if distance D (P.tail e) (P.head e) = 0 then chain P + 1
  else min (chain P + 1) (a P e + distance D (P.tail e) (P.head e) + b P e)

def contribution (x y : Vertex P M) : ℕ :=
  let t := distance (expand P M D) x y
  if 2 ≤ t then t else 0

theorem cost_exact {H : SimpleGraph V} (hD : Orients H D) (e : E) :
    a P e + 1 + b P e + (if D.Adj (P.tail e) (P.head e) then 0 else 1) ≤ cost P D e ∧
    (D.Adj (P.tail e) (P.head e) → cost P D e = a P e + 1 + b P e) := by
  have h₁ : 1 ≤ a P e ∧ a P e ≤ 2 := by unfold a;split <;> decide
  have h₂ : 1 ≤ b P e ∧ b P e ≤ 2 := by unfold b;split <;> decide
  have hc : 6 ≤ chain P := by unfold chain;split <;> decide
  have hiff := distance_eq_one_iff (x:=P.tail e) (y:=P.head e) hD
  by_cases h : D.Adj (P.tail e) (P.head e)
  · simp [cost,hiff.mpr h,h]
    omega
  · have hn := mt hiff.mp h
    simp [cost,h]
    split <;> omega

variable [Fintype E]
def errors : ℕ := (univ.filter fun e => ¬D.Adj (P.tail e) (P.head e)).card

theorem errors_pos {H : SimpleGraph V} (hc : chosen P F) (hF : Orients H F)
    (hD : Orients H D) (hne : D ≠ F) : 0 < errors P D := by
  by_contra! h
  have sub {x y} (hxy : F.Adj x y) : D.Adj x y := by
    obtain ⟨e,rfl,rfl⟩ := (hc x y).mp hxy
    by_contra he
    have pos : 0 < errors P D := card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    omega
  apply hne
  apply Digraph.ext
  funext x y
  apply propext
  refine ⟨fun hxy => ?_, sub⟩
  rcases (hF.support x y).mp ((hD.support x y).mpr (.inl hxy)) with h|h
  · exact h
  · exact (hD.asymmetric hxy (sub h)).elim

variable [Fintype V]

def residual : ℕ :=
  (∑ x : End E M, ∑ y : Core P, contribution P M D (.inl x) (.inr y)) +
  (∑ x : Core P, ∑ y : Vertex P M, contribution P M D (.inr x) y)

def remainderBound : ℕ :=
  let r := Fintype.card (Core P)
  (4 * Fintype.card E * M * r + r^2) * (r+1)

omit [Fintype E] [Fintype V] in
private theorem lr (e f : E) (i j : Fin M) :
    contribution P M D (left e i) (right f j) = if e=f then cost P D e else 0 := by
  by_cases h : e=f
  · subst f
    have h₁ : 0 < a P e := by unfold a;split <;> decide
    have h₂ : 0 < b P e := by unfold b;split <;> decide
    have hc : 6 ≤ chain P := by unfold chain;split <;> decide
    have hc' : 2 ≤ cost P D e := by unfold cost;split <;> omega
    unfold contribution
    rw [matched_distance]
    change (if 2 ≤ cost P D e then cost P D e else 0) = _
    simp [hc']
  · simp [contribution,unmatched_distance P D h,h]

theorem split_excess :
    excess (expand P M D) = (∑ e, cost P D e) * M^2 + residual P M D := by
  have leftSum (e : E) (i : Fin M) :
      (∑ y : End E M, contribution P M D (left e i) (.inl y)) = M * cost P D e := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    have leftNull (f : E) (j : Fin M) : contribution P M D (left e i) (left f j) = 0 := by
      simp [contribution,left_zero]
    simp only [leftNull,lr,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,
      zero_add,← mul_sum]
    simp
  have endpoint :
      (∑ x : End E M, ∑ y : End E M, contribution P M D (.inl x) (.inl y)) =
        (∑ e, cost P D e) * M^2 := by
    have rightNull (f : E) (j : Fin M) (x : End E M) :
        contribution P M D (right f j) (.inl x) = 0 := by
      simp [contribution,right_zero]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [leftSum,rightNull,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,
      add_zero,← mul_sum]
    ring
  change (∑ x : Vertex P M, ∑ y : Vertex P M, contribution P M D x y) = _
  rw [Fintype.sum_sum_type]
  have inner (x : End E M) : (∑ y, contribution P M D (.inl x) y) =
      (∑ y : End E M, contribution P M D (.inl x) (.inl y)) +
      ∑ y : Core P, contribution P M D (.inl x) (.inr y) := Fintype.sum_sum_type _
  simp only [inner,sum_add_distrib,endpoint,add_assoc,residual]

theorem residual_le : residual P M D ≤ remainderBound P M := by
  let r := Fintype.card (Core P)
  have bound (x y : Vertex P M) : contribution P M D x y ≤ r+1 := by
    simp only [contribution]
    split
    · exact distance_bound P D x y
    · exact Nat.zero_le _
  have comp : residual P M D ≤
      (∑ _ : End E M, ∑ _ : Core P, (r+1)) + (∑ _ : Core P, ∑ _ : Vertex P M, (r+1)) :=
    Nat.add_le_add (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => bound _ _)))
      (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => bound _ _)))
  apply comp.trans
  apply le_of_eq
  simp only [sum_const,card_univ,smul_eq_mul,remainderBound,r,Vertex,End,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin]
  ring

/-- The subtraction-free version of Lemma 3.2, valid also for the eight-vertex chain. -/
theorem gap {H : SimpleGraph V} (hc : chosen P F) (hF : Orients H F) (hD : Orients H D) :
    excess (expand P M F) + errors P D * M^2 ≤
      excess (expand P M D) + remainderBound P M := by
  have low : (∑ e, cost P F e) + errors P D ≤ ∑ e, cost P D e := by
    rw [errors,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have ha : F.Adj (P.tail e) (P.head e) := (hc _ _).mpr ⟨e,rfl,rfl⟩
    rw [(cost_exact P F hF e).2 ha]
    simpa only [ite_not] using (cost_exact P D hD e).1
  have hf := residual_le P M F
  have he := Nat.mul_le_mul_right (M^2) low
  rw [add_mul] at he
  rw [split_excess,split_excess]
  omega

theorem choose_many (b : ℕ) : ∃ M, remainderBound P M + b < M^2 := by
  let r := Fintype.card (Core P)
  let u := 4 * Fintype.card E * r * (r+1)
  let v := r^2 * (r+1) + b
  let K := u+v+1
  refine ⟨K, ?_⟩
  have h : 1 ≤ K := Nat.succ_pos _
  have vv := Nat.mul_le_mul_left v h
  rw [mul_one] at vv
  calc
    _ = u*K+v := by unfold remainderBound u v r;ring
    _ ≤ u*K+v*K := Nat.add_le_add_left vv _
    _ = (u+v)*K := by ring
    _ < K*K := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) h
    _ = _ := by ring

end
end WienerOrientations.Routes
