module

public import AdderBounds.GraphCodes
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Prod.Lex

@[expose] public section

/-! # Prescribed representatives and maximum score fibres
A binary flag is ordered by edge index; an integer score image is ordered by vertex.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {E V : Type} [DecidableEq E] [Fintype E] [LinearOrder V] [Fintype V] {m : ℕ}
def vector (ρ : Fin m ≃ E) (J : Finset E) :=
  toLex (fun j => decide (ρ j ∈ J))
def proposals (d : E → Edge V) (I : Finset E) (w : V → ℤ) :=
  I.powerset.filter (fun J => ∑ e ∈ J, column (d e) = w)
def firstRep (ρ : Fin m ≃ E) (d : E → Edge V) (I : Finset E) (w : V → ℤ) :=
  if h : (proposals d I w).Nonempty then
    (exists_min_image _ (vector ρ) h).choose else ∅
omit [Fintype E] in
theorem firstRep_spec (ρ : Fin m ≃ E) (d : E → Edge V) (I : Finset E) (w : V → ℤ)
    (hw : w ∈ imageSet d I) :
    firstRep ρ d I w ∈ proposals d I w ∧
    ∀ J ∈ proposals d I w, vector ρ (firstRep ρ d I w) ≤ vector ρ J := by
  obtain ⟨hJ,h⟩ := pick_spec hw
  have he : (proposals d I w).Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr hJ,h⟩⟩
  rw [firstRep,dite_eq_left he]
  exact (exists_min_image _ (vector ρ) he).choose_spec

def level (d : E → Edge V) (I : Finset E) (w : V → ℤ) :=
  univ.filter (fun y : E → Fin 16 =>
    observed (state2 ∘ y) = I ∧ scoreImage d (single ∘ state2 ∘ y) = w)
def Best (d : E → Edge V) (I : Finset E) (z : V → ℤ) :=
  (level d I z).Nonempty ∧
  ∀ w, (level d I w).card ≤ (level d I z).card ∧
    ((level d I w).card = (level d I z).card → toLex z ≤ toLex w)
theorem best_exists (d : E → Edge V) (I : Finset E) : ∃ z, Best d I z := by
  let words := univ.filter (fun y : E → Fin 16 => observed (state2 ∘ y) = I)
  let imgs := words.image (fun y => scoreImage d (single ∘ state2 ∘ y))
  have hw : words.Nonempty := by
    refine ⟨fun e => if e ∈ I then 0 else 4,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    ext e
    rw [observed,mem_filter]
    by_cases h : e∈I <;> simp [h,state2]
  have hi : imgs.Nonempty := hw.image _
  have eq (w : V → ℤ) : w ∈ imgs ↔ (level d I w).Nonempty := by
    simp [imgs,words,level,Finset.Nonempty]
  let freq := fun w => (level d I w).card
  obtain ⟨a,ha,ha'⟩ := exists_max_image imgs freq hi
  let winners := imgs.filter (fun w => freq w = freq a)
  have hwin : winners.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨z,hz,hz'⟩ := exists_min_image winners toLex hwin
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  refine ⟨z,(eq z).mp hz₁,?_⟩
  intro w
  by_cases h : w ∈ imgs
  · change freq w ≤ freq z ∧ (freq w=freq z → toLex z ≤ toLex w)
    rw [hz₂]
    exact ⟨ha' w h,fun he => hz' w (mem_filter.mpr ⟨h,he⟩)⟩
  have hz₃ := card_pos.mpr ((eq z).mp hz₁)
  have h0 := not_nonempty_iff_eq_empty.mp (mt (eq w).mpr h)
  rw [h0,card_empty]
  exact ⟨Nat.zero_le _,fun he => (hz₃.ne he).elim⟩

def target (d : E → Edge V) (I : Finset E) := (best_exists d I).choose

private theorem split (d : E → Edge V) (z : Finset E → V → ℤ) :
    (score2 d z).card = ∑ I, (level d I (z I)).card := by
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=fun y => observed (state2 ∘ y))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun I _ => congrArg Finset.card ?_
  ext y
  by_cases h : observed (state2 ∘ y) = I
  · simp only [score2,level,mem_filter,mem_univ,true_and,h,and_true]
  · simp only [score2,level,mem_filter,mem_univ,true_and,h,and_false,false_and]

theorem target_size (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    Q k (7/8) 1 ^ Fintype.card V ≤ ((score2 d (target d)).card : ℝ) / 16 ^ Fintype.card E := by
  obtain ⟨z,hz⟩ := score2_size d k hr
  refine hz.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  rw [split,split]
  exact sum_le_sum fun I _ => ((best_exists d I).choose_spec.2 (z I)).1

end AdderBounds.Graph.Clique
