module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import AdderBounds.TreeCuts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Local weights of selected configuration ends -/
open Finset
namespace AdderBounds.Graph.Config
variable {E V : Type} [DecidableEq V]

def ends (a : E → V) (S : Finset E) (v : V) := S.filter fun e => a e = v
def degree (a : E → V) (S : Finset E) (v : V) := (ends a S v).card
def marks (a : E → V) (S : Finset E) := ∏ v ∈ S.image a, degree a S v
def Leaf (a : E → V) (S : Finset E) : Prop :=
  1 < (S.image a).card ∧ ∃ i ∈ S, degree a S (a i) = 1

lemma used_iff (a : E → V) (S : Finset E) (v : V) :
    v ∈ S.image a ↔ 0 < degree a S v := by
  simp [degree, ends, card_pos, Finset.Nonempty]

lemma handshakes (a : E → V) (S : Finset E) :
    (∑ v ∈ S.image a, degree a S v) = S.card := by
  unfold degree ends
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
  exact fun i hi => mem_image_of_mem _ hi

private lemma twice_used (a : E → V) (S : Finset E) (hs : 1 < S.card) (h : ¬ Leaf a S) :
    2 * (S.image a).card ≤ S.card := by
  by_cases ha : (S.image a).card ≤ 1
  · omega
  have hd (v) (hv : v ∈ S.image a) : 2 ≤ degree a S v := by
    have hp := (used_iff a S v).mp hv
    by_contra hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact h ⟨by omega,i,hi,by omega⟩
  have hh := sum_le_sum (s := S.image a) (f := fun _ => 2) hd
  rw [handshakes, sum_const, smul_eq_mul, mul_comm] at hh
  exact hh

theorem leaf_exists (a b : E → V) (S T : Finset E) (h : S.card = T.card) (h' : 1 < S.card)
    (hsize : S.card + 1 = (S.image a).card + (T.image b).card) :
    Leaf a S ∨ Leaf b T := by
  by_contra! hn
  have h₁ := twice_used a S h' hn.1
  have h₂ := twice_used b T (h ▸ h') hn.2
  omega

variable [DecidableEq E]
variable {a : E → V} {S : Finset E} {i : E}

private lemma remove (hi : i ∈ S) (v : V) :
    degree a (S.erase i) v = degree a S v - (if a i = v then 1 else 0) := by
  unfold degree ends
  rw [filter_erase]
  by_cases h : a i = v
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)]
    simp [h]
  · have hn : i ∉ S.filter (fun e => a e = v) := fun he => h (mem_filter.mp he).2
    rw [erase_eq_of_notMem hn]
    simp [h]

private lemma remove_else (hi : i ∈ S) :
    (∏ v ∈ (S.image a).erase (a i), degree a (S.erase i) v) =
    ∏ v ∈ (S.image a).erase (a i), degree a S v := by
  exact prod_congr rfl fun v hv => by simp [remove hi, (mem_erase.mp hv).1.symm]

theorem marks_erase_leaf (hi : i ∈ S) (hl : degree a S (a i) = 1) :
    a i ∉ (S.erase i).image a ∧ ((S.erase i).image a).card = (S.image a).card - 1 ∧
      marks a (S.erase i) = marks a S := by
  have h : (S.erase i).image a = (S.image a).erase (a i) := by
    ext v
    rw [mem_erase, used_iff, used_iff, remove hi]
    by_cases he : v = a i
    · simp [he, hl]
    · simp [he, Ne.symm he]
  have hm := mem_image_of_mem a hi
  refine ⟨h ▸ ?_, ?_, ?_⟩
  · simp
  · rw [h, card_erase_of_mem hm]
  · unfold marks
    rw [h, remove_else hi]
    have hh := prod_erase_mul (S.image a) (degree a S) hm
    rwa [hl, mul_one] at hh

lemma erase_keeps_owners (hi : i ∈ S) (hl : 2 ≤ degree a S (a i)) :
    (S.erase i).image a = S.image a := by
  ext v
  rw [used_iff, used_iff, remove hi]
  by_cases h : a i = v
  · subst v; simp; omega
  · simp [h]

private lemma neighbour_factor (v : V) (hv : v ∈ S.image a) :
    (∑ i ∈ ends a S v, if 2 ≤ degree a S (a i) then marks a (S.erase i) else 0) =
      (degree a S v - 1) * marks a S := by
  let R := ∏ u ∈ (S.image a).erase v, degree a S u
  have hh (j : E) (hj : j ∈ ends a S v) :
      (if 2 ≤ degree a S (a j) then marks a (S.erase j) else 0) =
        R * (degree a S v - 1) := by
    obtain ⟨hi, h⟩ := mem_filter.mp hj
    subst v
    split
    · rename_i hl
      unfold marks
      rw [erase_keeps_owners hi hl, ← prod_erase_mul _ _ hv, remove_else hi, remove hi]
      simp [R]
    · rename_i hl
      rw [show degree a S (a j) - 1 = 0 by omega, mul_zero]
  have hm : marks a S = R * degree a S v := (prod_erase_mul _ _ hv).symm
  rw [sum_congr rfl hh, sum_const, smul_eq_mul, hm]
  change degree a S v * _ = _
  ac_rfl

theorem neighbour_sum (a : E → V) (S : Finset E) :
    (∑ i ∈ S with 2 ≤ degree a S (a i), marks a (S.erase i)) =
    (S.card - (S.image a).card) * marks a S := by
  have he : (∑ v ∈ S.image a, (degree a S v - 1)) + (S.image a).card = S.card := by
    calc
      _ = ∑ v ∈ S.image a, (degree a S v - 1 + 1) := by simp [sum_add_distrib]
      _ = ∑ v ∈ S.image a, degree a S v :=
        sum_congr rfl fun v hv => Nat.sub_add_cancel ((used_iff _ _ _).mp hv)
      _ = _ := handshakes a S
  rw [sum_filter, ← sum_fiberwise_of_maps_to (g := a) (t := S.image a)
    (fun i hi => mem_image_of_mem a hi), ← Nat.eq_sub_of_add_eq he, sum_mul]
  exact sum_congr rfl fun v hv => neighbour_factor v hv

end AdderBounds.Graph.Config
