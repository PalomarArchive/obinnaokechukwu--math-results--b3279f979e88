module

public import AdderBounds.Splice

@[expose] public section

/-! # Near-balanced orientation count by single-pair induction
Switching the erased orientation bit proves the precise factor two.
No independence is assumed between the choices at different vertices.
-/
noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

def goodProb (d : E → Edge V) (I : Finset E) :=
  avg (fun x => if Good d I x then 1 else 0)

def pairProb (d : E → Edge V) (I : Finset E) (v : V) (e f : E) :=
  avg (fun x => if Good d I x ∧ Opp d v e f x then 2 else 0)

private def flip (f : E) (x : E → Bool) := Function.update x f (!x f)

omit [Fintype E] in
private lemma flip_involutive (f : E) : Function.Involutive (flip f) := by
  intro x
  funext i
  by_cases hi : i = f <;> simp [flip, hi]

omit [Fintype E] in
private lemma good_flip (d : E → Edge V) (I : Finset E) (f : E) (x : E → Bool) :
    Good d (I.erase f) (flip f x) ↔ Good d (I.erase f) x := by
  have hn : net d (I.erase f) (flip f x) = net d (I.erase f) x := by
    funext w
    exact sum_congr rfl fun i hi => by simp [flip, (mem_erase.mp hi).1]
  unfold Good
  rw [hn]

omit [Fintype E] in
private lemma opp_flip {d : E → Edge V} {I : Finset E} {v : V} {e f : E}
    (he : e ∈ incident d I v) (hf : f ∈ incident d I v) (hne : e ≠ f) (x : E → Bool) :
    Opp d v e f (flip f x) ↔ ¬Opp d v e f x := by
  have ha := signed_unit (mem_filter.mp he).2 (x e)
  have hb := signed_unit (mem_filter.mp hf).2 (x f)
  have hs : signs (flip f x f) = -signs (x f) := by
    simp only [flip, Function.update_self]
    cases x f <;> simp [signs]
  have ht : flip f x e = x e := by simp [flip, hne]
  unfold Opp
  rw [hs, ht, neg_mul]
  omega

theorem pair_probability {d : E → Edge V} {I : Finset E} {v : V} {e f : E}
    (he : e ∈ incident d I v) (hf : f ∈ incident d I v) (hne : e ≠ f) :
    pairProb d I v e f = goodProb (splice d v e f) (I.erase f) := by
  let c (x : E → Bool) : ℝ := if Good d I x ∧ Opp d v e f x then 2 else 0
  let g (x : E → Bool) : ℝ := if Good (splice d v e f) (I.erase f) x then 1 else 0
  have eq (x : E → Bool) : c x + c (flip f x) = 2 * g x := by
    have ha := opp_flip he hf hne x
    unfold c g
    by_cases ho : Opp d v e f x
    · have hn := mt ha.mp (not_not.mpr ho)
      simp [ho, hn, splice_good he hf hne ho]
    · have hy := ha.mpr ho
      simp [ho, hy, splice_good he hf hne hy, good_flip]
  have hs : (∑ x, c (flip f x)) = ∑ x, c x :=
    Equiv.sum_comp ((flip_involutive f).toPerm _) c
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  rw [sum_add_distrib, hs, ← mul_sum, ← two_mul] at hh
  exact congrArg (fun z : ℝ => z / Fintype.card (E → Bool))
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh)

omit [DecidableEq E] [Fintype E] in
private lemma incident_net (d : E → Edge V) (I : Finset E) (v : V) (x : E → Bool) :
    (∑ e ∈ incident d I v, signs (x e) * column (d e) v) = net d I x v := by
  refine sum_subset (filter_subset _ _) fun i hi hn => ?_
  have hz : column (d i) v = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  simp [hz]

theorem sum_pairs (d : E → Edge V) (I : Finset E) (v : V) :
    (∑ e ∈ incident d I v, ∑ f ∈ incident d I v, pairProb d I v e f) =
      charge (incident d I v).card * goodProb d I := by
  unfold pairProb goodProb
  simp_rw [← avg_sum]
  unfold avg
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Good d I x
  · have hv := h v
    rw [← incident_net] at hv
    simpa [h, Opp] using opposites (incident d I v)
      (fun e => signs (x e) * column (d e) v)
      (fun _ he => signed_unit (mem_filter.mp he).2 _) hv
  · simp [h]

omit [DecidableEq E] [Fintype E] in
private lemma good_small {d : E → Edge V} {I : Finset E}
    (h : ∀ v, (incident d I v).card ≤ 1) (x : E → Bool) : Good d I x := by
  intro v
  rw [← incident_net]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h v) with hz | ho
  · simp [balance, card_eq_zero.mp hz]
  · obtain ⟨e, he⟩ := card_eq_one.mp ho
    have hmem : e ∈ incident d I v := by simp [he]
    rcases signed_unit (mem_filter.mp hmem).2 (x e) with hu | hu <;>
      norm_num [balance, he, hu]


private lemma charge_pos (j : ℕ) : 0 < charge (j+2) := by
  unfold charge
  have h : ((((j+2)%2) : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast (show (j+2)%2 ≤ 1 by omega)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma sum_pairs_lower {d : E → Edge V} {I : Finset E} {v : V}
    {j : ℕ} (hj : (incident d I v).card = j+2) (Q : ℝ)
    (h : ∀ e ∈ incident d I v, ∀ f ∈ incident d I v, e ≠ f → Q ≤ pairProb d I v e f) :
    ((j:ℝ)+2)*(j+1)*Q ≤ charge (j+2) * goodProb d I := by
  have hsum : (∑ _e ∈ incident d I v, ((j:ℝ)+1) * Q) =
      ((j:ℝ)+2)*(j+1)*Q := by simp [hj, mul_assoc]
  rw [← hsum, ← hj, ← sum_pairs]
  refine sum_le_sum fun e he => ?_
  have hzero : pairProb d I v e e = 0 := by simp [pairProb, Opp, avg]
  have hrow : (∑ _f ∈ (incident d I v).erase e, Q) = ((j:ℝ)+1) * Q := by
    simp [card_erase_of_mem he, hj]
  rw [← sum_erase_add _ _ he, hzero, add_zero, ← hrow]
  exact sum_le_sum fun f hf => h e he f (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm

variable [Fintype V]

theorem good_probability (d : E → Edge V) (I : Finset E) :
    (∏ v, budget (incident d I v).card) ≤ goodProb d I := by
  induction I using Finset.strongInductionOn generalizing d with
  | _ I ih =>
    by_cases h : ∀ v, (incident d I v).card ≤ 1
    · have hg : goodProb d I = 1 := by
        have hc : (Fintype.card (E → Bool) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr Fintype.card_pos).ne'
        simp only [goodProb, avg, ite_eq_left (good_small h _), sum_const, card_univ, nsmul_eq_mul,
          mul_one, div_self hc]
      rw [hg]
      exact le_of_eq (prod_eq_one fun v _ => budget_small _ (h v))
    push Not at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨j,hj⟩ : ∃ j, (incident d I v).card = j+2 :=
      ⟨(incident d I v).card - 2, by omega⟩
    let R := ∏ w ∈ univ.erase v, budget (incident d I w).card
    have hp (e) (he : e ∈ incident d I v) (f) (hf : f ∈ incident d I v) (hne : e ≠ f) :
        R * budget j ≤ pairProb d I v e f := by
      rw [pair_probability he hf hne]
      apply le_trans _ (ih _ (erase_ssubset (mem_filter.mp hf).1) (splice d v e f))
      rw [← prod_erase_mul _ _ (mem_univ v)]
      have hd := splice_degree he hf hne v
      rw [hj, ite_eq_left ⟨he, hf⟩] at hd
      have hm := Nat.add_right_cancel hd
      rw [← hm]
      refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => budget_nonneg _) ?_)
        (budget_nonneg j)
      intro w _
      rw [splice_degree he hf hne w]
      split
      · exact budget_two _
      · simp
    apply (mul_le_mul_iff_right₀ (charge_pos j)).mp
    rw [← prod_erase_mul _ _ (mem_univ v), hj]
    change charge (j+2) * (R * budget (j+2)) ≤ _
    rw [mul_left_comm, charge_budget, ← mul_assoc, mul_comm R, mul_assoc]
    exact sum_pairs_lower hj (R * budget j) hp

end AdderBounds.Graph
