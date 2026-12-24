module
public import OrdinalGraphEmbeddings.SortedArcs
public import OrdinalGraphEmbeddings.InfiniteRamsey
import OrdinalGraphEmbeddings.SeparatedOrderGeometry
import all OrdinalGraphEmbeddings.SeparatedOrderGeometry
import all OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.SortedArcs

public section

namespace OrdinalGraphEmbeddings

/-- Membership of both tuples in one actual set of naturals. -/
def tuplePairIn {r : ℕ} (M : Set ℕ) (x y : IncreasingTuple ℕ r) : Prop :=
  ∀ k, x k ∈ M ∧ y k ∈ M

/-- The comparison profile, true precisely at strict increases. -/
def increasingProfile {r : ℕ} (x y : IncreasingTuple ℕ r) : Fin r → Bool :=
  fun k ↦ decide (x k < y k)

/-- Sorting recovers any separated pair, not just a single-drop arc. -/
theorem sortedProfile_roundtrip {r : ℕ} {x y : IncreasingTuple ℕ r}
    (h : Separated x y) :
    tupleFromPairs (sortedPairedEntries h) (fun k ↦ !(increasingProfile x y k)) = x ∧
      tupleFromPairs (sortedPairedEntries h) (increasingProfile x y) = y := by
  have eval (k : Fin r) (b : Bool) :
      sortedPairedEntries h (pairedSlot k b) = if b then max (x k) (y k) else min (x k) (y k) :=
    pairedEntries_at_slot x y k b
  constructor
  · ext k
    rw [tupleFromPairs_apply, eval]
    by_cases hlt : x k < y k
    · simp [increasingProfile, hlt, min_eq_left hlt.le]
    · have hgt : y k < x k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (h.1 k))
      simp [increasingProfile, hlt, max_eq_left hgt.le]
  · ext k
    rw [tupleFromPairs_apply, eval]
    by_cases hlt : x k < y k
    · simp [increasingProfile, hlt, max_eq_right hlt.le]
    · have hgt : y k < x k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (h.1 k))
      simp [increasingProfile, hlt, min_eq_right hgt.le]

/-- Exchanging endpoints reverses every comparison of a separated pair. -/
theorem separated_profile_swap {r : ℕ} {x y : IncreasingTuple ℕ r}
    (h : Separated x y) :
    Separated y x ∧ increasingProfile y x = fun k ↦ !(increasingProfile x y k) := by
  constructor
  · refine ⟨fun k ↦ (h.1 k).symm, ?_⟩
    intro i j hij
    simpa only [max_comm (y i) (x i), min_comm (y j) (x j)] using h.2 i j hij
  · funext k
    by_cases hlt : x k < y k
    · simp [increasingProfile, hlt, not_lt_of_ge hlt.le]
    · have hgt : y k < x k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (h.1 k))
      simp [increasingProfile, hlt, hgt]

/-- One genuine infinite set homogenizes all relation/profile comparisons. -/
theorem separated_profiles_homogeneous {r s : ℕ}
    (orders : Fin s → IncreasingTuple ℕ r → IncreasingTuple ℕ r → Prop) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ table : Fin s → (Fin r → Bool) → Bool,
      ∀ (j : Fin s) (x y : IncreasingTuple ℕ r), Separated x y → tuplePairIn M x y →
        (orders j x y ↔ table j (increasingProfile x y) = true) := by
  classical
  let paint (B : {B : Finset ℕ // B.card = 2*r}) (j : Fin s) (p : Fin r → Bool) : Bool :=
    let e := B.val.orderEmbOfFin B.property
    decide (orders j (tupleFromPairs e (fun k ↦ !(p k))) (tupleFromPairs e p))
  obtain ⟨M, _, hM, table, htable⟩ :=
    infiniteRamsey (2*r) Set.univ Set.infinite_univ paint
  refine ⟨M, hM, table, ?_⟩
  intro j x y hxy hmem
  let e := sortedPairedEntries hxy
  let B := entryFinset e
  have hB : (↑B.val : Set ℕ) ⊆ M := by
    apply (entryFinset_subset_iff e M).mpr
    intro j
    let k := pairedCoordinate j
    change (if j.val%2 = 0 then min (x k) (y k) else max (x k) (y k)) ∈ M
    by_cases h : x k ≤ y k
    · rw [min_eq_left h, max_eq_right h]
      split
      · exact (hmem k).1
      · exact (hmem k).2
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
      split
      · exact (hmem k).2
      · exact (hmem k).1
  have hbit := congrFun (congrFun (htable B.val B.property hB) j) (increasingProfile x y)
  let p := increasingProfile x y
  have he : B.val.orderEmbOfFin B.property = e := entryFinset_sorted e
  obtain ⟨hx, hy⟩ := sortedProfile_roundtrip hxy
  change decide (orders j (tupleFromPairs (B.val.orderEmbOfFin B.property) (fun k ↦ !(p k)))
    (tupleFromPairs (B.val.orderEmbOfFin B.property) p)) = table j p at hbit
  rw [he, show tupleFromPairs e (fun k ↦ !(p k)) = x from hx,
    show tupleFromPairs e p = y from hy] at hbit
  rw [← hbit, decide_eq_true_eq]

private noncomputable def meetProfiles {r : ℕ} (U : Finset (Fin r → Bool)) : Fin r → Bool := by
  classical
  exact fun i ↦ decide (∀ A ∈ U, A i = true)

private theorem meetProfiles_empty {r : ℕ} :
    meetProfiles (∅ : Finset (Fin r → Bool)) = fun _ ↦ true := by
  classical
  funext i
  simp [meetProfiles]

private theorem meetProfiles_insert {r : ℕ} (U : Finset (Fin r → Bool)) (A : Fin r → Bool) :
    meetProfiles (insert A U) = fun i ↦ A i && meetProfiles U i := by
  classical
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [meetProfiles, decide_eq_true_eq, Bool.and_eq_true, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h A (Or.inl rfl), fun B hB ↦ h B (Or.inr hB)⟩
  · rintro ⟨ha, hb⟩ B (rfl | hB)
    · exact ha
    · exact hb B hB

private theorem winningProfile_decisive {r : ℕ} (T : (Fin r → Bool) → Bool)
    (hone : T (fun _ ↦ true) = true)
    (hcompl : ∀ A, T (fun i ↦ !(A i)) = !(T A))
    (hinter : ∀ A B, T A = true → T B = true → T (fun i ↦ A i && B i) = true) :
    ∃ i : Fin r, ∀ A, T A = true ↔ A i = true := by
  classical
  have hzero : T (fun _ ↦ false) = false := by simpa only [hone, Bool.not_true] using hcompl (fun _ ↦ true)
  let W := Finset.univ.filter (fun A ↦ T A = true)
  have win (A : Fin r → Bool) : A ∈ W ↔ T A = true := by simp [W]
  have hmeet (U : Finset (Fin r → Bool)) (hU : ∀ A ∈ U, T A = true) :
      T (meetProfiles U) = true := by
    induction U using Finset.induction_on with
    | empty => simpa only [meetProfiles_empty] using hone
    | @insert A U _hAU ih =>
      rw [meetProfiles_insert]
      exact hinter A (meetProfiles U) (hU A (Finset.mem_insert_self _ _))
        (ih (fun B hB ↦ hU B (Finset.mem_insert_of_mem hB)))
  have hm := hmeet W (fun A hA ↦ (win A).mp hA)
  have hi : ∃ i : Fin r, meetProfiles W i = true := by
    by_contra hn
    have he : meetProfiles W = fun _ ↦ false := by
      funext i
      exact Bool.eq_false_of_not_eq_true (fun h ↦ hn ⟨i, h⟩)
    rw [he, hzero] at hm
    exact Bool.noConfusion hm
  obtain ⟨i, hi⟩ := hi
  have hall : ∀ A ∈ W, A i = true := by simpa only [meetProfiles, decide_eq_true_eq] using hi
  refine ⟨i, fun A ↦ ⟨fun ha ↦ hall A ((win A).mpr ha), ?_⟩⟩
  intro hiA
  by_contra hn
  have hc : T (fun k ↦ !(A k)) = true := by
    rw [hcompl A, Bool.eq_false_of_not_eq_true hn]
    rfl
  have hw := hall (fun k ↦ !(A k)) ((win _).mpr hc)
  simp only [hiA, Bool.not_true, Bool.false_eq_true] at hw

private theorem eq_profile_of_pointwise {r : ℕ} {x y : IncreasingTuple ℕ r}
    (A : Fin r → Bool) (h : ∀ i, x i < y i ↔ A i = true) :
    increasingProfile x y = A := by
  funext i
  exact Bool.eq_iff_iff.mpr (by simpa only [increasingProfile, decide_eq_true_eq] using h i)

/-- Lemma 3: finitely many well-orders have simultaneous decisive coordinates. -/
theorem separated_wellOrders_decisiveCoordinates {r s : ℕ} (hr : 1 ≤ r)
    (orders : Fin s → IncreasingTuple ℕ r → IncreasingTuple ℕ r → Prop)
    (hOrders : ∀ j : Fin s, IsWellOrder (IncreasingTuple ℕ r) (orders j)) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ phi : Fin s → Fin r,
      ∀ (j : Fin s) (x y : IncreasingTuple ℕ r), Separated x y → tuplePairIn M x y →
        (orders j x y ↔ x (phi j) < y (phi j)) := by
  classical
  obtain ⟨M, hM, table, htable⟩ := separated_profiles_homogeneous orders
  let _ : Infinite M := Set.infinite_coe_iff.mpr hM
  let m := Nat.orderEmbeddingOfSet M
  have hm (n : ℕ) : m n ∈ M := (Nat.orderEmbeddingOfSet_range M) ▸ ⟨n, rfl⟩
  let i0 : Fin r := ⟨0, by omega⟩
  have neqOnSeparated {x y : IncreasingTuple ℕ r} (hxy : Separated x y) : x ≠ y := by
    intro he
    exact hxy.1 i0 (congrArg (fun (z : IncreasingTuple ℕ r) ↦ z i0) he)
  have tripMem (A B : Fin r → Bool) (p q : Fin 3) :
      tuplePairIn M (profileTripleTuple m A B p) (profileTripleTuple m A B q) := by
    intro i
    exact ⟨hm _, hm _⟩
  have decisive (j : Fin s) : ∃ i : Fin r, ∀ A, table j A = true ↔ A i = true := by
    let _ : IsWellOrder (IncreasingTuple ℕ r) (orders j) := hOrders j
    have hone : table j (fun _ ↦ true) = true := by
      by_contra hn
      let stages := staircaseTuple (r := r) m
      have hdesc (n : ℕ) : orders j (stages (n + 1)) (stages n) := by
        obtain ⟨hs, hinc⟩ := staircaseTuple_step (r := r) m n
        have hmem : tuplePairIn M (stages n) (stages (n+1)) :=
          fun _ ↦ ⟨hm _, hm _⟩
        have hprof : increasingProfile (stages n) (stages (n+1)) = fun _ ↦ true :=
          eq_profile_of_pointwise _ (fun i ↦ ⟨fun _ ↦ rfl, fun _ ↦ hinc i⟩)
        rcases trichotomous_of (orders j) (stages n) (stages (n + 1)) with hbefore | heq | hafter
        · apply False.elim
          apply hn
          rw [← hprof]
          exact (htable j _ _ hs hmem).mp hbefore
        · exact (neqOnSeparated hs heq).elim
        · exact hafter
      obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := (hOrders j).wf.has_min (Set.range stages) ⟨_, 0, rfl⟩
      exact hmin (stages (n+1)) ⟨n+1,rfl⟩ (hdesc n)
    have hcompl (A : Fin r → Bool) : table j (fun i ↦ !(A i)) = !(table j A) := by
      let B : Fin r → Bool := fun _ ↦ true
      let x := profileTripleTuple m A B 0
      let y := profileTripleTuple m A B 1
      obtain ⟨hxy, _, _, hpatterns⟩ := profileTripleTuple_patterns m A B
      have hprof : increasingProfile x y = A :=
        eq_profile_of_pointwise A (fun i ↦ (hpatterns i).1)
      obtain ⟨hyx, hswap⟩ := separated_profile_swap hxy
      change increasingProfile y x = (fun i ↦ !(increasingProfile x y i)) at hswap
      rw [hprof] at hswap
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', ← hswap, ← hprof]
      have hx : orders j x y ↔ table j (increasingProfile x y) = true :=
        htable j x y hxy (tripMem A B 0 1)
      have hy : orders j y x ↔ table j (increasingProfile y x) = true :=
        htable j y x hyx (tripMem A B 1 0)
      constructor
      · intro hy'
        exact Bool.eq_false_of_not_eq_true (fun hx' ↦ asymm_of (orders j) (hx.mpr hx') (hy.mpr hy'))
      · intro hx'
        apply hy.mp
        rcases trichotomous_of (orders j) x y with h | he | h
        · have bad := hx.mp h
          rw [hx'] at bad
          exact Bool.noConfusion bad
        · exact (neqOnSeparated hxy he).elim
        · exact h
    have hinter (A B : Fin r → Bool) (ha : table j A = true) (hb : table j B = true) :
        table j (fun i ↦ A i && B i) = true := by
      let x := profileTripleTuple m A B 0
      let y := profileTripleTuple m A B 1
      let z := profileTripleTuple m A B 2
      obtain ⟨hxy, hyz, hxz, hp⟩ := profileTripleTuple_patterns m A B
      have hpA : increasingProfile x y = A := eq_profile_of_pointwise _ (fun i ↦ (hp i).1)
      have hpB : increasingProfile y z = B := eq_profile_of_pointwise _ (fun i ↦ (hp i).2.1)
      have hpC : increasingProfile x z = (fun i ↦ A i && B i) :=
        eq_profile_of_pointwise _ (fun i ↦ (hp i).2.2)
      have hA : orders j x y := (htable j x y hxy (tripMem A B 0 1)).mpr (hpA ▸ ha)
      have hB : orders j y z := (htable j y z hyz (tripMem A B 1 2)).mpr (hpB ▸ hb)
      have hC : orders j x z := trans_of (orders j) hA hB
      rw [← hpC]
      exact (htable j x z hxz (tripMem A B 0 2)).mp hC
    exact winningProfile_decisive (table j) hone hcompl hinter
  choose phi hphi using decisive
  refine ⟨M, hM, phi, ?_⟩
  intro j x y hsep hmem
  rw [htable j x y hsep hmem, hphi j (increasingProfile x y)]
  simp only [increasingProfile, decide_eq_true_eq]

end OrdinalGraphEmbeddings
