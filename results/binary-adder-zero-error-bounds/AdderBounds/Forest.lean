module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation

@[expose] public section

/-! # Forests and distinct incidence images (Lemma 9)
Edge labels, not endpoint pairs, index every subset. A forest is characterized
by each edge being a bridge; a path may run in either direction.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E : Type}

structure Edge (V : Type) where
  tail : V
  head : V

def link (d : E → Edge V) (I : Finset E) (x y : V) :=
  ∃ e ∈ I, (d e).tail = x ∧ (d e).head = y

variable [DecidableEq E]
def Acyclic (d : E → Edge V) (I : Finset E) : Prop :=
  ∀ e ∈ I, ¬Relation.EqvGen (link d (I.erase e)) (d e).tail (d e).head

open scoped Classical in
def forests (d : E → Edge V) (I : Finset E) :=
  I.powerset.filter (Acyclic d)

variable [DecidableEq V]
def unitAt (v : V) : V → ℤ := fun w => if w = v then 1 else 0
def column (e : Edge V) := unitAt e.head - unitAt e.tail
open scoped Classical in
def imageSet (d : E → Edge V) (I : Finset E) :=
  I.powerset.image (fun J => ∑ e ∈ J, column (d e))

def rename (e : Edge V) (x : V) := if x = e.tail then e.head else x

def contract (e : Edge V) (d : E → Edge V) (j : E) : Edge V :=
  ⟨rename e (d j).tail, rename e (d j).head⟩

open Relation
open scoped Classical

omit [DecidableEq V] [DecidableEq E] in
private lemma lift_path {r s : V → V → Prop}
    (hs : ∀ x y, s x y → EqvGen r x y) {x y : V} (h : EqvGen s x y) :
    EqvGen r x y := by
  induction h with
  | rel x y he => exact hs x y he
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

omit [DecidableEq E] in
private lemma to_renamed {d : E → Edge V} {J : Finset E} {e : E}
    (he : e ∈ J) (x : V) : EqvGen (link d J) x (rename (d e) x) := by
  unfold rename
  split
  · rename_i h
    exact .rel _ _ ⟨e, he, h.symm, rfl⟩
  · exact .refl _

/-- Removing a forest edge and identifying its endpoints cannot create a cycle.
A hypothetical walk lifts by traversing the contracted edge whenever needed. -/
theorem contract_acyclic {d : E → Edge V} {J : Finset E} {e : E}
    (hJ : Acyclic d J) (he : e ∈ J) :
    Acyclic (contract (d e) d) (J.erase e) := by
  intro j hj path
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  have hev : e ∈ J.erase j := mem_erase.mpr ⟨hne.symm, he⟩
  have reach := to_renamed (d:=d) hev
  apply hJ j hj
  refine .trans _ _ _ (reach _) (.trans _ _ _ ?_ (.symm _ _ (reach _)))
  refine lift_path ?_ path
  rintro _ _ ⟨k, hk, rfl, rfl⟩
  have hk' : k ∈ J.erase j := mem_erase.mpr
    ⟨(mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).2⟩
  exact .trans _ _ _ (.symm _ _ (reach _))
    (.trans _ _ _ (.rel _ _ ⟨k, hk', rfl, rfl⟩) (reach _))

private lemma forest_split (d : E → Edge V) (I : Finset E) (e : E) :
    (forests d (insert e I)).card ≤
      (forests d I).card + (forests (contract (d e) d) I).card := by
  let H := forests (contract (d e) d) I
  have h : forests d (insert e I) ⊆ forests d I ∪ H.image (insert e) := by
    intro J hJ
    obtain ⟨hj, ac⟩ := mem_filter.mp hJ
    have sub := mem_powerset.mp hj
    by_cases he : e ∈ J
    · apply mem_union.mpr
      right
      refine mem_image.mpr ⟨J.erase e, ?_, insert_erase he⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, contract_acyclic ac he⟩
      intro k hk
      exact (mem_insert.mp (sub (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    · apply mem_union.mpr
      left
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ac⟩
      intro k hk
      exact (mem_insert.mp (sub hk)).resolve_left (by intro h; exact he (h ▸ hk))
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

omit [DecidableEq V] in
private lemma loop_bound (d : E → Edge V) (I : Finset E) (e : E)
    (h : (d e).tail = (d e).head) :
    (forests d (insert e I)).card ≤ (forests d I).card := by
  apply card_le_card
  intro J hJ
  obtain ⟨hj, ac⟩ := mem_filter.mp hJ
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ac⟩
  intro k hk
  rcases mem_insert.mp (mem_powerset.mp hj hk) with rfl | kI
  · exact False.elim (ac k hk (h ▸ EqvGen.refl _))
  · exact kI

/-- Add the two endpoint coordinates at the head, zeroing the tail. -/
def merge (e : Edge V) : (V → ℤ) →+ (V → ℤ) where
  toFun x v := if v = e.tail then 0 else if v = e.head then x v + x e.tail else x v
  map_zero' := by ext; simp
  map_add' x y := by
    ext v
    simp only [Pi.add_apply]
    split
    · simp
    · split <;> omega

private lemma merge_unit (e : Edge V) (h : e.tail ≠ e.head) (w : V) :
    merge e (unitAt w) = unitAt (rename e w) := by
  funext v
  by_cases hw : w = e.tail
  · subst w
    by_cases hv : v = e.tail
    · subst v
      simp [merge, unitAt, rename, h]
    · simp [merge, unitAt, rename, hv]
  · by_cases hv : v = e.tail
    · subst v
      simp [merge, unitAt, rename, hw, Ne.symm hw]
    · simp [merge, unitAt, rename, hv, hw, Ne.symm hw]

omit [DecidableEq E] in
private lemma merge_column (d : E → Edge V) (e : Edge V) (h : e.tail ≠ e.head) (j : E) :
    merge e (column (d j)) = column (contract e d j) := by
  rw [column, map_sub, merge_unit e h, merge_unit e h]
  rfl

private lemma merge_self (e : Edge V) (h : e.tail ≠ e.head) :
    merge e (column e) = 0 := by
  rw [column, map_sub, merge_unit e h, merge_unit e h]
  simp [rename, h.symm]

omit [DecidableEq E] in
private lemma image_projection (d : E → Edge V) (I : Finset E) (e : Edge V)
    (h : e.tail ≠ e.head) :
    imageSet (contract e d) I = (imageSet d I).image (merge e) := by
  unfold imageSet
  rw [image_image]
  apply image_congr
  intro J _
  simp only [Function.comp_apply, map_sum, merge_column d e h]

private lemma image_subset (d : E → Edge V) (I : Finset E) (e : E) :
    imageSet d I ⊆ imageSet d (insert e I) := by
  intro x hx
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨J, mem_powerset.mpr ((mem_powerset.mp hJ).trans (subset_insert _ _)), rfl⟩

private lemma add_column (d : E → Edge V) (I : Finset E) (e : E) (he : e ∉ I)
    {x : V → ℤ} (hx : x ∈ imageSet d I) :
    column (d e) + x ∈ imageSet d (insert e I) := by
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
  have hs := mem_powerset.mp hJ
  exact mem_image.mpr ⟨insert e J, mem_powerset.mpr (insert_subset_insert e hs),
    sum_insert (fun hj => he (hs hj))⟩

private lemma new_point (d : E → Edge V) (I : Finset E) (e : E) (he : e ∉ I)
    (h : (d e).tail ≠ (d e).head) :
    imageSet (contract (d e) d) I ⊆
      (imageSet d (insert e I) \ imageSet d I).image (merge (d e)) := by
  rw [image_projection d I _ h]
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_image.mp hz
  let S := (imageSet d I).filter (fun y => merge (d e) y = z)
  obtain ⟨y,hy,hmax⟩ := S.exists_max_image (fun y => y (d e).head)
    ⟨x, mem_filter.mpr ⟨hx,hz⟩⟩
  obtain ⟨hy,eq⟩ := mem_filter.mp hy
  have hz' : merge (d e) (column (d e) + y) = z := by
    rw [map_add, merge_self _ h, zero_add, eq]
  refine mem_image.mpr ⟨column (d e) + y, mem_sdiff.mpr ⟨add_column d I e he hy, ?_⟩, hz'⟩
  intro H
  have impossible := hmax _ (mem_filter.mpr ⟨H,hz'⟩)
  simp [column, unitAt, h.symm] at impossible

theorem image_step (d : E → Edge V) (I : Finset E) (e : E) (he : e ∉ I)
    (h : (d e).tail ≠ (d e).head) :
    (imageSet d I).card + (imageSet (contract (d e) d) I).card ≤
      (imageSet d (insert e I)).card := by
  have hle := (card_le_card (new_point d I e he h)).trans card_image_le
  rw [add_comm]
  exact (Nat.add_le_add_right hle _).trans
    (le_of_eq (card_sdiff_add_card_eq_card (image_subset d I e)))

/-- Lemma 9. A supported binary vector is identified with the subset of
labels carrying a one. Parallel edges remain distinct through contraction. -/
theorem image_lower (d : E → Edge V) (I : Finset E) :
    (forests d I).card ≤ (imageSet d I).card := by
  induction I using Finset.induction_on generalizing d with
  | empty =>
    apply le_trans (card_filter_le _ _)
    simp [imageSet]
  | @insert e I he ih =>
    by_cases h : (d e).tail = (d e).head
    · exact (loop_bound d I e h).trans ((ih d).trans (card_le_card (image_subset d I e)))
    · exact (forest_split d I e).trans
        ((Nat.add_le_add (ih d) (ih (contract (d e) d))).trans (image_step d I e he h))

end AdderBounds.Graph
