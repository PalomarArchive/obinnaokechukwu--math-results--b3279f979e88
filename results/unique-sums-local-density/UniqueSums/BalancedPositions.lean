module

public import UniqueSums.Dyadic

@[expose] public section

/-! # Assigning the free digit positions with bounded discrepancy
At position n choose a coordinate whose prior count minus α_i n is least.
The errors sum to zero, so this minimum is ≤0. No coordinate exceeds quota
by more than one; zero total error then bounds the shortfall as well. -/
namespace UniqueSums
open scoped BigOperators Classical

noncomputable def leastCoord {r : ℕ} (hr : 0<r) (err : Fin r → ℝ) : Fin r :=
  (Finset.exists_min_image Finset.univ err ⟨⟨0,hr⟩, Finset.mem_univ _⟩).choose

private theorem leastCoord_le {r : ℕ} (hr : 0<r) (err : Fin r → ℝ) (j : Fin r) :
    err (leastCoord hr err) ≤ err j :=
  (Finset.exists_min_image Finset.univ err ⟨⟨0,hr⟩, Finset.mem_univ _⟩).choose_spec.2 _ (Finset.mem_univ j)

noncomputable def totals {r : ℕ} (hr : 0<r) (α : Fin r → ℝ) : ℕ → Fin r → ℕ
  | 0 => fun _ => 0
  | n+1 => fun j => totals hr α n j + if j=leastCoord hr (fun i => (totals hr α n i:ℝ) - α i*n) then 1 else 0

/-- The value at v owns that exact bit position (therefore ownership is a partition). -/
noncomputable def bitOwner {r : ℕ} (hr : 0<r) (α : Fin r → ℝ) (n : ℕ) : Fin r :=
  leastCoord hr (fun i => (totals hr α n i:ℝ)-α i*n)

def freeCount {r : ℕ} (owner : ℕ → Fin r) (i : Fin r) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => owner j=i).card

@[simp] theorem freeCount_succ {r : ℕ} (o : ℕ → Fin r) (i : Fin r) (n : ℕ) :
    freeCount o i (n+1) = freeCount o i n + if o n=i then 1 else 0 := by
  simp [freeCount,Finset.range_add_one,Finset.filter_insert,add_ite]
  split <;> simp_all [Finset.card_insert_of_notMem]

private theorem totals_eq_count {r : ℕ} (hr : 0<r) (α : Fin r → ℝ) (i : Fin r) (n : ℕ) :
    totals hr α n i = freeCount (bitOwner hr α) i n := by
  induction n with
  | zero => simp [totals,freeCount]
  | succ n ih =>
    rw [freeCount_succ]
    change (totals hr α n i + if i=bitOwner hr α n then 1 else 0) = _
    rw [ih]; simp only [eq_comm]

private theorem total_slots {r : ℕ} (hr : 0<r) (α : Fin r → ℝ) (n : ℕ) :
    ∑ i, totals hr α n i = n := by
  induction n with
  | zero => simp [totals]
  | succ n ih => simp [totals,Finset.sum_add_distrib,ih]

private theorem zero_total_error {r : ℕ} (hr : 0<r) {α : Fin r → ℝ}
    (hs : ∑ i, α i=1) (n : ℕ) :
    ∑ i, ((totals hr α n i:ℝ)-α i*n)=0 := by
  rw [Finset.sum_sub_distrib, ←Nat.cast_sum, total_slots, ←Finset.sum_mul,hs]; ring

private theorem count_error_le_one {r : ℕ} (hr : 0<r) {α : Fin r → ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i, α i=1) (n : ℕ) :
    ∀ i, (totals hr α n i:ℝ)-α i*n ≤ 1 := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    intro i
    let err j := (totals hr α n j:ℝ)-α j*n
    have hbest : err (bitOwner hr α n) ≤ 0 := by
      by_contra! h
      have hall (j : Fin r) : 0<err j := h.trans_le (leastCoord_le hr err j)
      have hp := Finset.sum_pos (s := Finset.univ) (fun j _ => hall j)
        (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨⟨0,hr⟩,Finset.mem_univ _⟩)
      exact (lt_irrefl (0:ℝ)) (hp.trans_eq (zero_total_error hr hs n))
    change ((totals hr α n i + (if i=bitOwner hr α n then 1 else 0):ℕ):ℝ)-α i*(n+1:ℕ) ≤ 1
    by_cases hi : i=bitOwner hr α n
    · rw [ite_eq_left hi]; dsimp [err] at hbest
      rw [←hi] at hbest; push_cast; nlinarith [ha i]
    · rw [ite_eq_right hi]; push_cast; nlinarith [ih i,ha i]

/-- All columns of one partition have bounded count error at *all* heights. -/
theorem balanced_position_partition {r : ℕ} (hr : 0<r) {α : Fin r → ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i,α i=1) :
    ∃ o : ℕ → Fin r, ∀ i n, |(freeCount o i n:ℝ)-α i*n| ≤ r := by
  refine ⟨bitOwner hr α,?_⟩
  intro i n; rw [←totals_eq_count]
  let err j := (totals hr α n j:ℝ)-α j*n
  have hle (j) : err j ≤ 1 := count_error_le_one hr ha hs n j
  have H := Finset.sum_le_sum (s := Finset.univ.erase i) (f := err) (g := fun _ => (1:ℝ))
             (fun j _ => hle j)
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Htotal := Finset.sum_erase_add Finset.univ err (Finset.mem_univ i)
  rw [show ∑ j,err j=0 from zero_total_error hr hs n] at Htotal
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _)] at H
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_sub (show 1≤r from hr),Nat.cast_one,
    mul_one] at H
  change |err i| ≤ r
  exact abs_le.mpr ⟨by linarith,(hle i).trans hr'⟩

end UniqueSums
