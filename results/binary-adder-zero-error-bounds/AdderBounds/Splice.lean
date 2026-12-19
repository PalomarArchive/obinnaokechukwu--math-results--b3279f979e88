module

public import AdderBounds.Pairing

@[expose] public section

/-! # Splicing a pair of incident ends
The erased sign is left as a free bit in the sample space. If the other
endpoints coincide, the spliced column is zero and incurs no constraint.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def signs (b : Bool) : ℤ := if b then 1 else -1

def incident (d : E → Edge V) (I : Finset E) (v : V) :=
  I.filter fun e => column (d e) v ≠ 0

def net (d : E → Edge V) (I : Finset E) (x : E → Bool) (v : V) :=
  ∑ e ∈ I, signs (x e) * column (d e) v

def Good (d : E → Edge V) (I : Finset E) (x : E → Bool) :=
  ∀ v, balance (incident d I v).card (net d I x v)

def Opp (d : E → Edge V) (v : V) (e f : E) (x : E → Bool) :=
  signs (x e) * column (d e) v ≠ signs (x f) * column (d f) v

def other (v : V) (a : Edge V) := if a.head = v then a.tail else a.head
def pair (v : V) (a b : Edge V) : Edge V :=
  if column a v = 1 then ⟨other v a, other v b⟩ else ⟨other v b, other v a⟩

def splice (d : E → Edge V) (v : V) (e f : E) :=
  Function.update d e (pair v (d e) (d f))

lemma column_small (a : Edge V) (w : V) : column a w = 0 ∨ column a w = 1 ∨ column a w = -1 := by
  simp only [column, unitAt, Pi.sub_apply]
  split_ifs <;> norm_num

lemma column_unit {a : Edge V} {w : V} (h : column a w ≠ 0) :
    column a w = 1 ∨ column a w = -1 := (column_small a w).resolve_left h

omit [DecidableEq E] in
lemma signed_unit {a : Edge V} {w : V} (h : column a w ≠ 0) (b : Bool) :
    signs b * column a w = 1 ∨ signs b * column a w = -1 := by
  rcases column_unit h with h | h <;> cases b <;> simp [h, signs]

private lemma column_away {a : Edge V} {v : V} (h : column a v ≠ 0) (w : V) :
    column a w = column a v * (unitAt v w - unitAt (other v a) w) := by
  obtain ⟨t,u⟩ := a
  by_cases hv : u = v
  · subst u
    have ht : t ≠ v := by rintro rfl; simp [column] at h
    simp [column, other, unitAt, Ne.symm ht]
  · have ht : t = v := by
      by_contra hn
      simp [column, unitAt, Ne.symm hn, Ne.symm hv] at h
    subst t
    simp [column, other, unitAt, hv, Ne.symm hv]

lemma column_pair {a b : Edge V} {v : V} (ha : column a v ≠ 0) (hb : column b v ≠ 0) (w : V) :
    column (pair v a b) w = column a w - column a v * column b v * column b w := by
  rw [column_away ha w, column_away hb w]
  unfold pair
  rcases column_unit ha with h | h <;> rcases column_unit hb with k | k <;>
    simp only [h, k] <;> norm_num [column]

private lemma pair_support {a b : Edge V} {v : V}
    (ha : column a v ≠ 0) (hb : column b v ≠ 0) (w : V) :
    (if column a w ≠ 0 then 1 else 0) + (if column b w ≠ 0 then 1 else 0) =
    (if column (pair v a b) w ≠ 0 then 1 else 0) +
      (if column a w ≠ 0 ∧ column b w ≠ 0 then 2 else 0 : ℕ) := by
  have hc := column_small (pair v a b) w
  have hk := column_pair ha hb w
  have hl := column_small a w
  have hr := column_small b w
  have hm : column (pair v a b) w = column a w + column b w ∨
      column (pair v a b) w = column a w - column b w := by
    rcases column_unit ha with h | h <;> rcases column_unit hb with k | k <;>
      simp [h, k] at hk <;> simp [hk]
  split_ifs <;> omega

private lemma pair_sign {a b : Edge V} {v : V} (ha : column a v ≠ 0) (hb : column b v ≠ 0)
    {x y : Bool} (ho : signs x * column a v ≠ signs y * column b v) (w : V) :
    signs x * column (pair v a b) w = signs x * column a w + signs y * column b w := by
  have hh : signs y = -(signs x * column a v * column b v) := by
    rcases column_unit ha with h | h <;> rcases column_unit hb with k | k <;>
      cases x <;> cases y <;> simp [h, k, signs] at ho ⊢
  rw [column_pair ha hb, hh]
  ring

variable {d : E → Edge V} {I : Finset E} {v : V} {e f : E}
variable (he : e ∈ incident d I v) (hf : f ∈ incident d I v) (hne : e ≠ f)
include he hf hne

omit hf in
private lemma rest_sum {M : Type} [AddCommMonoid M] (g : E → Edge V → M) :
    (∑ i ∈ I.erase f, g i (splice d v e f i)) =
      (∑ i ∈ (I.erase f).erase e, g i (d i)) + g e (pair v (d e) (d f)) := by
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨hne, (mem_filter.mp he).1⟩)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp [splice, (mem_erase.mp hi).1]
  · simp [splice]

private lemma old_sum {M : Type} [AddCommMonoid M] (g : E → Edge V → M) :
    (∑ i ∈ I, g i (d i)) =
      (∑ i ∈ (I.erase f).erase e, g i (d i)) + (g e (d e) + g f (d f)) := by
  rw [← sum_erase_add _ _ (mem_filter.mp hf).1, ← sum_erase_add _ _
    (mem_erase.mpr ⟨hne, (mem_filter.mp he).1⟩), add_assoc]

theorem splice_degree (w : V) :
    (incident d I w).card = (incident (splice d v e f) (I.erase f) w).card +
      if e ∈ incident d I w ∧ f ∈ incident d I w then 2 else 0 := by
  let g (_ : E) (a : Edge V) : ℕ := if column a w ≠ 0 then 1 else 0
  have hold := old_sum he hf hne g
  have hnew := rest_sum he hne g
  have h := pair_support (mem_filter.mp he).2 (mem_filter.mp hf).2 w
  simp only [g, sum_boole, Nat.cast_id] at hold hnew
  simp only [incident, mem_filter, (mem_filter.mp he).1, (mem_filter.mp hf).1, true_and]
  rw [hold, hnew, h, add_assoc]

theorem splice_net {x : E → Bool} (ho : Opp d v e f x) (w : V) :
    net (splice d v e f) (I.erase f) x w = net d I x w := by
  let g (i : E) (a : Edge V) := signs (x i) * column a w
  exact (rest_sum he hne g).trans ((congrArg (_ + ·)
    (pair_sign (mem_filter.mp he).2 (mem_filter.mp hf).2 ho w)).trans
    (old_sum he hf hne g).symm)

theorem splice_good {x : E → Bool} (ho : Opp d v e f x) :
    Good d I x ↔ Good (splice d v e f) (I.erase f) x := by
  unfold Good balance
  refine forall_congr' fun w => ?_
  rw [splice_net he hf hne ho, splice_degree he hf hne w]
  split <;> simp

end AdderBounds.Graph
