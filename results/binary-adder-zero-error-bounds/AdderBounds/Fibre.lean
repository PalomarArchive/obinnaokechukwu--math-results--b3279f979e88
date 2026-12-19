module

public import AdderBounds.Orientation

@[expose] public section

/-! # A large fibre for incidence images and indegrees (Lemma 10)
The net is twice indegree minus degree, including for orientation
bits equal to zero. Nonzero columns are counted with their labels.
-/
noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def imageBits (d : E → Edge V) (I : Finset E) (x : E → Bool) (v : V) :=
  ∑ e ∈ I, if x e then column (d e) v else 0

def indegree (d : E → Edge V) (I : Finset E) (x : E → Bool) (v : V) :=
  (I.filter (fun e => signs (x e) * column (d e) v = 1)).card

def fibreProb {T : Type} [Fintype E] (a : (E → Bool) → T) (z : T) :=
  avg fun x => if a x = z then 1 else 0

variable [Fintype V] [Fintype E]
def retention (d : E → Edge V) (I : Finset E) := ∏ v, central (incident d I v).card

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem net_image (d : E → Edge V) (I : Finset E) (x : E → Bool) (v : V) :
    net d I x v = 2 * imageBits d I x v - ∑ e ∈ I, column (d e) v := by
  unfold net imageBits
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases x e <;> simp [signs]
  ring

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem net_indegree (d : E → Edge V) (I : Finset E) (x : E → Bool) (v : V) :
    net d I x v = 2 * (indegree d I x v : ℤ) - (incident d I v).card := by
  unfold net indegree incident
  rw [← sum_boole, ← sum_boole, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases column_small (d e) v with h | h | h <;> cases x e <;> norm_num [h, signs]

private def options (j : ℕ) : Finset ℤ := if j % 2 = 0 then {0} else {1,-1}

private lemma mem_options (j : ℕ) (z : ℤ) : z ∈ options j ↔ balance j z := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [options, balance, h, sq_eq_one_iff]

private lemma card_options (j : ℕ) : ((options j).card : ℝ) = targetCount j := by
  unfold options targetCount
  split <;> norm_num

private def targets (d : E → Edge V) (I : Finset E) :=
  Fintype.piFinset (fun v => options (incident d I v).card)

omit [Fintype E] [DecidableEq E] in
private lemma mem_targets (d : E → Edge V) (I : Finset E) (z : V → ℤ) :
    z ∈ targets d I ↔ ∀ v, balance (incident d I v).card (z v) := by
  simp [targets, Fintype.mem_piFinset, mem_options]

private lemma all_targets (d : E → Edge V) (I : Finset E) :
    (∑ z ∈ targets d I, fibreProb (net d I) z) = goodProb d I := by
  unfold fibreProb goodProb
  rw [← avg_sum]
  congr 1
  funext x
  calc
    _ = (if net d I x ∈ targets d I then (1 : ℝ) else 0) := by
      rw [← sum_ite_eq (targets d I) (net d I x) (fun _ => (1 : ℝ))]
      exact sum_congr rfl fun z _ => by split <;> simp_all
    _ = (if Good d I x then 1 else 0) := by
      have hh : net d I x ∈ targets d I ↔ Good d I x := mem_targets d I _
      exact if_congr hh rfl rfl

theorem large_net (d : E → Edge V) (I : Finset E) :
    ∃ z, (∀ v, balance (incident d I v).card (z v)) ∧
      retention d I ≤ fibreProb (net d I) z := by
  have hn : (targets d I).Nonempty := by
    refine ⟨fun v => if (incident d I v).card % 2 = 0 then 0 else 1, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro v
    unfold options
    split <;> simp
  have h : (∑ _z ∈ targets d I, retention d I) ≤
      ∑ z ∈ targets d I, fibreProb (net d I) z := by
    rw [all_targets, sum_const, nsmul_eq_mul]
    unfold targets retention
    rw [Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
    simp_rw [card_options]
    exact good_probability d I
  obtain ⟨z,hz,hz'⟩ := exists_le_of_sum_le hn h
  exact ⟨z, (mem_targets d I z).mp hz, hz'⟩

omit [Fintype E] [DecidableEq E] in
lemma retention_pos (d : E → Edge V) (I : Finset E) : 0 < retention d I := by
  refine prod_pos fun v _ => ?_
  unfold central binMass
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ _))) (by positivity)

private lemma large_transfer {T : Type} (d : E → Edge V) (I : Finset E)
    (a : (E → Bool) → T)
    (h : ∀ x y, net d I x = net d I y → a x = a y) :
    ∃ z, retention d I ≤ fibreProb a z := by
  obtain ⟨b,_,hb⟩ := large_net d I
  have hp : 0 < fibreProb (net d I) b := (retention_pos d I).trans_le hb
  have hx : ∃ x, net d I x = b := by
    by_contra! hn
    simp [fibreProb, avg, hn] at hp
  obtain ⟨x,hx⟩ := hx
  refine ⟨a x, hb.trans (avg_mono fun y => ?_)⟩
  by_cases he : net d I y = b
  · simp [he, h y x (he.trans hx.symm)]
  · simp [he]
    split <;> norm_num

theorem large_image (d : E → Edge V) (I : Finset E) :
    ∃ z, retention d I ≤ fibreProb (imageBits d I) z := by
  refine large_transfer d I _ fun x y h => ?_
  funext v
  have hh := congrFun h v
  rw [net_image, net_image] at hh
  omega

theorem large_indegree (d : E → Edge V) (I : Finset E) :
    ∃ z, retention d I ≤ fibreProb (indegree d I) z := by
  refine large_transfer d I _ fun x y h => ?_
  funext v
  have hh := congrFun h v
  rw [net_indegree, net_indegree] at hh
  omega

theorem balanced (d : E → Edge V) (I : Finset E) (he : ∀ v, (incident d I v).card % 2 = 0) :
    retention d I ≤ fibreProb (indegree d I) (fun v => (incident d I v).card / 2) := by
  obtain ⟨b, hb, hb'⟩ := large_net d I
  refine hb'.trans (avg_mono fun x => ?_)
  by_cases hx : net d I x = b
  · have ha : indegree d I x = (fun v => (incident d I v).card / 2) := by
      funext v
      have hz : b v = 0 := by simpa [balance, he] using hb v
      have hk := congrFun hx v
      rw [net_indegree, hz] at hk
      omega
    simp [ha, hx]
  · simp [hx]
    split <;> norm_num

end AdderBounds.Graph
