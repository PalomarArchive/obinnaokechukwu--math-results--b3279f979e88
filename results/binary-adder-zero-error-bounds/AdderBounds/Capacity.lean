module

public import AdderBounds.Channel

@[expose] public section

/-! # Finite-code counting and passage to the supremum
The positive-length hypothesis is explicit on each passage to rates.
-/
noncomputable section
open Finset
namespace AdderBounds
variable {t n : ℕ}

theorem output_le (A : Books t n) (x : Message A) (i : Fin n) : output A x i ≤ t := by
  calc
    _ ≤ ∑ _ : Fin t, 1 := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ ((x j).val i).isLt)
    _ = t := by simp

theorem count (t n : ℕ) (A : Books t n) (he : ZeroError A) :
    Fintype.card (Message A) ≤ (t+1)^n := by
  let f : Message A → Word n (Fin (t+1)) :=
    fun x i => ⟨output A x i, Nat.lt_succ_of_le (output_le A x i)⟩
  have hi : Function.Injective f := by
    intro x y h
    exact he.2 (funext fun i => congrArg Fin.val (congrFun h i))
  simpa [Word, Fintype.card_fun] using Fintype.card_le_of_injective f hi

theorem message_card (A : Books t n) :
    Fintype.card (Message A) = ∏ j, (A j).card := by
  simp [Message, Fintype.card_pi, Fintype.card_coe]

theorem message_pos {A : Books t n} (he : ZeroError A) :
    0 < Fintype.card (Message A) := by
  rw [message_card]
  exact prod_pos fun j _ => Finset.card_pos.mpr (he.1 j)

theorem rate_eq_log_card {A : Books t n} (he : ZeroError A) :
    rate A = Real.logb 2 (Fintype.card (Message A)) / n := by
  unfold rate
  rw [message_card, Nat.cast_prod, Real.logb_prod]
  intro j _
  exact ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (he.1 j)))

theorem rate_le {A : Books t n} (hn : 0 < n) (he : ZeroError A) :
    rate A ≤ Real.logb 2 ((t:ℝ) + 1) := by
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [rate_eq_log_card he, div_le_iff₀ hpos, mul_comm, ← Real.logb_pow]
  apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (message_pos he))
  exact_mod_cast count t n A he

theorem zero_attainable (t : ℕ) : (0:ℝ) ∈ attainable t := by
  let f : Word 1 (Fin 2) := fun _ => 0
  let A : Books t 1 := fun _ => {f}
  refine ⟨1, by decide, A, ⟨fun _ => singleton_nonempty _, ?_⟩, ?_⟩
  · intro x y _
    funext j
    exact Subtype.ext ((mem_singleton.mp (x j).property).trans
      (mem_singleton.mp (y j).property).symm)
  · simp [rate, A]

theorem bounded (t : ℕ) : BddAbove (attainable t) := by
  refine ⟨Real.logb 2 ((t:ℝ)+1), ?_⟩
  rintro _ ⟨n, hn, A, he, rfl⟩
  exact rate_le hn he

theorem upper_transfer {t : ℕ} {r : ℝ}
    (hr : ∀ {n}, 0 < n → ∀ A : Books t n, ZeroError A → rate A ≤ r) :
    capacity t ≤ r := by
  apply csSup_le ⟨0, zero_attainable t⟩
  rintro _ ⟨n, hn, A, he, rfl⟩
  exact hr hn A he

theorem lower_transfer {t n : ℕ} (hn : 0 < n) (A : Books t n) (he : ZeroError A) :
    rate A ≤ capacity t :=
  le_csSup (bounded t) ⟨n, hn, A, he, rfl⟩

theorem strict_lower_iff {r : ℝ} :
    r < capacity t ↔ ∃ n : ℕ, 0 < n ∧ ∃ A : Books t n, ZeroError A ∧ r < rate A := by
  constructor
  · intro h
    by_contra hno
    apply h.not_ge
    apply upper_transfer
    intro n hn A he
    exact le_of_not_gt fun h' => hno ⟨n, hn, A, he, h'⟩
  · rintro ⟨n, hn, A, he, h'⟩
    exact lt_of_lt_of_le h' (lower_transfer hn A he)

end AdderBounds
