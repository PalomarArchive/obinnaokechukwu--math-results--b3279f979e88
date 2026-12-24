module
public import OrdinalGraphEmbeddings.AlternatingWalk
public import Mathlib.Data.Finset.Sort
import all OrdinalGraphEmbeddings.AlternatingWalk
import all OrdinalGraphEmbeddings.Interface

public section
namespace OrdinalGraphEmbeddings

/-- The first or second slot of consecutive block k, with zero-based index 2k or 2k+1. -/
def pairedSlot {r : ℕ} (k : Fin r) (second : Bool) : Fin (2*r) :=
  ⟨2*k.val + (if second then 1 else 0), by split <;> omega⟩

/-- The block containing a slot in the list of 2r entries. -/
def pairedCoordinate {r : ℕ} (j : Fin (2*r)) : Fin r :=
  ⟨j.val/2, by omega⟩

private theorem pairedSlot_cross {r : ℕ} {k l : Fin r} (hkl : k < l)
    (a b : Bool) : pairedSlot k a < pairedSlot l b := by
  have hval : k.val < l.val := hkl
  change (2*k.val + (if a then 1 else 0)) < (2*l.val + (if b then 1 else 0))
  split <;> split <;> omega

private theorem pairedSlot_low_high {r : ℕ} (k : Fin r) :
    pairedSlot k false < pairedSlot k true := by
  change 2*k.val < 2*k.val + 1
  omega

/-- Choosing one position in each successive pair of slots preserves order. -/
theorem pairedChoice_strictMono {r : ℕ} (pick : Fin r → Bool) :
    StrictMono (fun k ↦ pairedSlot k (pick k)) := by
  exact fun _ _ h ↦ pairedSlot_cross h _ _

/-- Build the increasing tuple selected by the given choices in a sorted list. -/
def tupleFromPairs {r : ℕ} (u : Fin (2*r) ↪o ℕ) (pick : Fin r → Bool) :
    IncreasingTuple ℕ r :=
  OrderEmbedding.ofStrictMono (fun k ↦ u (pairedSlot k (pick k)))
    (u.strictMono.comp (pairedChoice_strictMono pick))

private theorem tupleFromPairs_apply {r : ℕ} (u : Fin (2*r) ↪o ℕ)
    (pick : Fin r → Bool) (k : Fin r) :
    tupleFromPairs u pick k = u (pairedSlot k (pick k)) := rfl

/-- Complementary choices give a separated pair with the prescribed comparisons. -/
theorem tupleFromPairs_separated_pattern {r : ℕ} (u : Fin (2*r) ↪o ℕ) (pick : Fin r → Bool) :
    Separated (tupleFromPairs u pick) (tupleFromPairs u (fun k ↦ !(pick k))) ∧
      (∀ k : Fin r, tupleFromPairs u pick k < tupleFromPairs u (fun j ↦ !(pick j)) k ↔
        pick k = false) := by
  constructor
  · constructor
    · intro k heq
      have hi := u.injective (by simpa only [tupleFromPairs_apply] using heq)
      have hv := congrArg Fin.val hi
      cases h : pick k <;> simp [pairedSlot, h] at hv
    · intro i j hij
      have hij' : i < j := by change i.val < j.val; omega
      simp only [tupleFromPairs_apply, max_lt_iff, lt_min_iff]
      exact ⟨⟨u.strictMono (pairedSlot_cross hij' _ _), u.strictMono (pairedSlot_cross hij' _ _)⟩,
        ⟨u.strictMono (pairedSlot_cross hij' _ _), u.strictMono (pairedSlot_cross hij' _ _)⟩⟩
  · intro k
    simp only [tupleFromPairs_apply, u.lt_iff_lt]
    cases h : pick k
    · simpa [h] using pairedSlot_low_high k
    · simpa [h] using not_lt_of_ge (pairedSlot_low_high k).le

/-- First endpoint of the ordered pair of type i selected by the sorted entries. -/
def sortedDropSource {r : ℕ} (u : Fin (2*r) ↪o ℕ) (i : Fin r) : IncreasingTuple ℕ r :=
  tupleFromPairs u (fun k ↦ decide (k = i))

/-- Second endpoint of that ordered pair. -/
def sortedDropTarget {r : ℕ} (u : Fin (2*r) ↪o ℕ) (i : Fin r) : IncreasingTuple ℕ r :=
  tupleFromPairs u (fun k ↦ !(decide (k = i)))

/-- Every sorted collection of 2r entries realizes one arc of each prescribed type. -/
theorem sortedDrop_isDrop {r : ℕ} (u : Fin (2*r) ↪o ℕ) (i : Fin r) :
    DirectedDrop i (sortedDropSource u i) (sortedDropTarget u i) := by
  have h := tupleFromPairs_separated_pattern u (fun k ↦ decide (k = i))
  refine ⟨h.1, ?_, ?_⟩
  · unfold sortedDropSource sortedDropTarget
    simp only [tupleFromPairs_apply, decide_true, Bool.not_true]
    exact u.strictMono (pairedSlot_low_high i)
  · intro k hk
    apply (h.2 k).mpr
    simp [hk]

/-- List the smaller then larger member of each adjacent block of entries. -/
def pairedEntries {r : ℕ} (x y : IncreasingTuple ℕ r) (j : Fin (2*r)) : ℕ :=
  let k := pairedCoordinate j
  if j.val % 2 = 0 then min (x k) (y k) else max (x k) (y k)

private theorem pairedEntries_at_slot {r : ℕ} (x y : IncreasingTuple ℕ r)
    (k : Fin r) (b : Bool) :
    pairedEntries x y (pairedSlot k b) = if b then max (x k) (y k) else min (x k) (y k) := by
  cases b with
  | false =>
    have hc : pairedCoordinate (pairedSlot k false) = k := Fin.ext (by
      change (2*k.val+0)/2 = k.val
      omega)
    have hp : (pairedSlot k false).val % 2 = 0 := by
      change (2*k.val+0)%2 = 0
      omega
    simp [pairedEntries, hc, hp]
  | true =>
    have hc : pairedCoordinate (pairedSlot k true) = k := Fin.ext (by
      change (2*k.val+1)/2 = k.val
      omega)
    have hp : (pairedSlot k true).val % 2 ≠ 0 := by
      change (2*k.val+1)%2 ≠ 0
      omega
    simp [pairedEntries, hc, hp]

/-- The paired entry list of a separated pair is strictly increasing. -/
theorem pairedEntries_strictMono {r : ℕ} {x y : IncreasingTuple ℕ r}
    (h : Separated x y) : StrictMono (pairedEntries x y) := by
  intro p q hpq
  let a := pairedCoordinate p
  let b := pairedCoordinate q
  have hpq' : p.val < q.val := hpq
  have hab : a.val ≤ b.val := by
    dsimp [a,b,pairedCoordinate]
    omega
  have hpUpper : pairedEntries x y p ≤ max (x a) (y a) := by
    change (if p.val%2 = 0 then min (x a) (y a) else max (x a) (y a)) ≤ _
    split
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact le_rfl
  have hqLower : min (x b) (y b) ≤ pairedEntries x y q := by
    change _ ≤ (if q.val%2 = 0 then min (x b) (y b) else max (x b) (y b))
    split
    · exact le_rfl
    · exact (min_le_left _ _).trans (le_max_left _ _)
  by_cases hEq : a = b
  · have hHalf : p.val/2 = q.val/2 := congrArg Fin.val hEq
    have hpEven : p.val%2 = 0 := by omega
    have hqOdd : q.val%2 ≠ 0 := by omega
    change (if p.val%2 = 0 then min (x a) (y a) else max (x a) (y a)) <
      (if q.val%2 = 0 then min (x b) (y b) else max (x b) (y b))
    rw [ite_eq_left hpEven, ite_eq_right hqOdd, ← hEq]
    exact min_lt_max.mpr (h.1 a)
  · have hne : a.val ≠ b.val := fun heq ↦ hEq (Fin.ext heq)
    have haSucc : a.val+1 < r := by have hb := b.isLt; omega
    let c : Fin r := ⟨a.val+1,haSucc⟩
    have hc : c ≤ b := by change a.val+1 ≤ b.val; omega
    have hgap : max (x a) (y a) < min (x c) (y c) := h.2 a c rfl
    have hmin : min (x c) (y c) ≤ min (x b) (y b) :=
      min_le_min (x.monotone hc) (y.monotone hc)
    exact hpUpper.trans_lt (hgap.trans_le (hmin.trans hqLower))

/-- The strict sorted enumeration recovered from a separated pair. -/
def sortedPairedEntries {r : ℕ} {x y : IncreasingTuple ℕ r} (h : Separated x y) :
    Fin (2*r) ↪o ℕ :=
  OrderEmbedding.ofStrictMono (pairedEntries x y) (pairedEntries_strictMono h)

/-- A directed drop supplies the separated-pair condition. -/
theorem directedDrop_separated {r : ℕ} {x y : IncreasingTuple ℕ r} {i : Fin r}
    (h : DirectedDrop i x y) : Separated x y := by
  unfold DirectedDrop at h
  exact h.1

/-- Sorting the entries of an actual arc and selecting its type recovers both endpoints. -/
theorem sortedDrop_roundtrip {r : ℕ} {x y : IncreasingTuple ℕ r} (i : Fin r)
    (h : DirectedDrop i x y) :
    sortedDropSource (sortedPairedEntries (directedDrop_separated h)) i = x ∧
      sortedDropTarget (sortedPairedEntries (directedDrop_separated h)) i = y := by
  have h' := h
  unfold DirectedDrop at h'
  let u := sortedPairedEntries (directedDrop_separated h)
  have hs (k : Fin r) (b : Bool) :
      u (pairedSlot k b) = if b then max (x k) (y k) else min (x k) (y k) :=
    pairedEntries_at_slot x y k b
  constructor
  · ext k
    change u (pairedSlot k (decide (k=i))) = x k
    rw [hs]
    by_cases hk : k=i
    · subst k
      simp [max_eq_left h'.2.1.le]
    · simp [hk, min_eq_left (h'.2.2 k hk).le]
  · ext k
    change u (pairedSlot k (!(decide (k=i)))) = y k
    rw [hs]
    by_cases hk : k=i
    · subst k
      simp [min_eq_right h'.2.1.le]
    · simp [hk, max_eq_right (h'.2.2 k hk).le]

/-- The genuine unordered set of entries of any increasing k-entry list. -/
def entryFinset {k : ℕ} (u : Fin k ↪o ℕ) : {B : Finset ℕ // B.card = k} :=
  ⟨Finset.univ.map u.toEmbedding, by simp⟩

/-- Sorting the entry set returns the original increasing list. -/
theorem entryFinset_sorted {k : ℕ} (u : Fin k ↪o ℕ) :
    (entryFinset u).1.orderEmbOfFin (entryFinset u).2 = u := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- The unordered entries belong to S exactly when all positions do. -/
theorem entryFinset_subset_iff {k : ℕ} (u : Fin k ↪o ℕ) (S : Set ℕ) :
    (↑(entryFinset u).1 : Set ℕ) ⊆ S ↔ ∀ j : Fin k, u j ∈ S := by
  constructor
  · intro h j
    exact h (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · intro h n hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hn
    exact h j

end OrdinalGraphEmbeddings
