module
public import OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.Interface

public section

namespace OrdinalGraphEmbeddings

/-- The literal index of the unanimous staircase before applying the enumeration. -/
def staircaseIndex {r : ℕ} (n : ℕ) (i : Fin r) : ℕ :=
  n + 3 * i.val

theorem staircaseIndex_strictMono {r : ℕ} (n : ℕ) :
    StrictMono (staircaseIndex (r := r) n) := by
  intro i j hij
  have hval : i.val < j.val := hij
  unfold staircaseIndex
  omega

/-- The manuscript's tuple m_(n+3i) in the given increasing enumeration. -/
def staircaseTuple {r : ℕ} (m : ℕ ↪o ℕ) (n : ℕ) : IncreasingTuple ℕ r :=
  OrderEmbedding.ofStrictMono (fun i ↦ m (staircaseIndex n i))
    (m.strictMono.comp (staircaseIndex_strictMono n))

/-- The next step is unanimous and separated in every consecutive coordinate block. -/
theorem staircaseTuple_step {r : ℕ} (m : ℕ ↪o ℕ) (n : ℕ) :
    Separated (staircaseTuple (r := r) m n) (staircaseTuple m (n + 1)) ∧
      ∀ i : Fin r, staircaseTuple m n i < staircaseTuple m (n + 1) i := by
  have mono (i : Fin r) : staircaseTuple m n i < staircaseTuple m (n + 1) i := by
    apply m.strictMono
    change n + 3*i.val < n + 1 + 3*i.val
    omega
  refine ⟨⟨fun i ↦ (mono i).ne, ?_⟩, mono⟩
  intro i j hij
  rw [max_eq_right (mono i).le, min_eq_left (mono j).le]
  apply m.strictMono
  change n + 1 + 3*i.val < n + 3*j.val
  omega

/-- Source table offsets for x, y, z. Cases use (A_i,B_i) in that order. -/
def profileTripleOffset (a b : Bool) (t : Fin 3) : Fin 3 :=
  if a then
    if b then t else if t = 0 then 1 else if t = 1 then 2 else 0
  else
    if b then (if t = 0 then 2 else if t = 1 then 0 else 1) else 2 - t

/-- Each coordinate occupies a separate consecutive block of length three. -/
def profileTripleIndex {r : ℕ} (A B : Fin r → Bool) (t : Fin 3) (i : Fin r) : ℕ :=
  3 * i.val + (profileTripleOffset (A i) (B i) t).val

theorem profileTripleIndex_strictMono {r : ℕ} (A B : Fin r → Bool) (t : Fin 3) :
    StrictMono (profileTripleIndex A B t) := by
  intro i j hij
  have hval : i.val < j.val := hij
  have hi := (profileTripleOffset (A i) (B i) t).isLt
  have hj := (profileTripleOffset (A j) (B j) t).isLt
  unfold profileTripleIndex
  omega

/-- Exact separated pattern triple in the actual underlying enumeration. -/
def profileTripleTuple {r : ℕ} (m : ℕ ↪o ℕ) (A B : Fin r → Bool) (t : Fin 3) :
    IncreasingTuple ℕ r :=
  OrderEmbedding.ofStrictMono (fun i ↦ m (profileTripleIndex A B t i))
    (m.strictMono.comp (profileTripleIndex_strictMono A B t))

/-- All three actual tuple pairs are separated and give the source's comparison table. -/
theorem profileTripleTuple_patterns {r : ℕ} (m : ℕ ↪o ℕ) (A B : Fin r → Bool) :
    let x := profileTripleTuple m A B 0
    let y := profileTripleTuple m A B 1
    let z := profileTripleTuple m A B 2
    Separated x y ∧ Separated y z ∧ Separated x z ∧
      ∀ i : Fin r, (x i < y i ↔ A i = true) ∧
        (y i < z i ↔ B i = true) ∧ (x i < z i ↔ (A i && B i) = true) := by
  dsimp only
  have hxy (i : Fin r) :
      ((profileTripleOffset (A i) (B i) 0).val < (profileTripleOffset (A i) (B i) 1).val ↔
        A i = true) ∧ profileTripleOffset (A i) (B i) 0 ≠ profileTripleOffset (A i) (B i) 1 := by
    cases A i <;> cases B i <;> decide
  have hyz (i : Fin r) :
      ((profileTripleOffset (A i) (B i) 1).val < (profileTripleOffset (A i) (B i) 2).val ↔
        B i = true) ∧ profileTripleOffset (A i) (B i) 1 ≠ profileTripleOffset (A i) (B i) 2 := by
    cases A i <;> cases B i <;> decide
  have hxz (i : Fin r) :
      ((profileTripleOffset (A i) (B i) 0).val < (profileTripleOffset (A i) (B i) 2).val ↔
        (A i && B i) = true) ∧
        profileTripleOffset (A i) (B i) 0 ≠ profileTripleOffset (A i) (B i) 2 := by
    cases A i <;> cases B i <;> decide
  have sep (p q : Fin 3)
      (hne : ∀ i, profileTripleOffset (A i) (B i) p ≠ profileTripleOffset (A i) (B i) q) :
      Separated (profileTripleTuple m A B p) (profileTripleTuple m A B q) := by
    constructor
    · intro i h
      apply hne i
      apply Fin.ext
      unfold profileTripleTuple at h
      have hv := m.injective h
      change 3*i.val + (profileTripleOffset (A i) (B i) p).val =
        3*i.val + (profileTripleOffset (A i) (B i) q).val at hv
      omega
    · intro i j hij
      have gap (t u : Fin 3) : profileTripleTuple m A B t i < profileTripleTuple m A B u j := by
        apply m.strictMono
        change 3*i.val + (profileTripleOffset (A i) (B i) t).val <
          3*j.val + (profileTripleOffset (A j) (B j) u).val
        have ht := (profileTripleOffset (A i) (B i) t).isLt
        omega
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨gap p p, gap q p⟩, ⟨gap p q, gap q q⟩⟩
  have compare (p q : Fin 3) (i : Fin r) :
      profileTripleTuple m A B p i < profileTripleTuple m A B q i ↔
        (profileTripleOffset (A i) (B i) p).val < (profileTripleOffset (A i) (B i) q).val := by
    change m (profileTripleIndex A B p i) < m (profileTripleIndex A B q i) ↔ _
    rw [m.lt_iff_lt]
    unfold profileTripleIndex
    omega
  refine ⟨sep 0 1 (fun i ↦ (hxy i).2), sep 1 2 (fun i ↦ (hyz i).2),
    sep 0 2 (fun i ↦ (hxz i).2), ?_⟩
  intro i
  exact ⟨(compare 0 1 i).trans (hxy i).1, (compare 1 2 i).trans (hyz i).1,
    (compare 0 2 i).trans (hxz i).1⟩

end OrdinalGraphEmbeddings
