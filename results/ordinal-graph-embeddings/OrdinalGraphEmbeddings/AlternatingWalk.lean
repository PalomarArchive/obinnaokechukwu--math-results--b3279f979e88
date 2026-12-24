module
public import OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.Interface

/-! # Directed drops and the explicit alternating walk

The constructive part of Proposition 2 uses a single path
whose successive steps alternate two designated decreases. -/

public section
open scoped Ordinal
universe u

namespace OrdinalGraphEmbeddings

/-- The type of an ordered directed step is unique. -/
theorem directedDrop_type_unique {r : ℕ} (x y : IncreasingTuple ℕ r) (i j : Fin r)
    (hi : DirectedDrop i x y) (hj : DirectedDrop j x y) : i = j := by
  by_contra h
  exact (not_lt_of_gt hj.2.1) (hi.2.2 j (Ne.symm h))

/-- Actual coordinatewise inclusion of natural tuples into an infinite ordinal product. -/
def natTupleToOrdinal {r : ℕ} {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (x : IncreasingTuple ℕ r) : ProductVertex r α :=
  fun k ↦ ⟨(x k : Ordinal.{u}), (Ordinal.natCast_lt_omega0 (x k)).trans_le hα⟩

/-- Every manuscript arc joins adjacent tuples in the actual ordinal product. -/
theorem directedDrop_ordinal_adj {r : ℕ} {α : Ordinal.{u}} (hr : 2 ≤ r)
    (hα : Ordinal.omega0 ≤ α) (i : Fin r) {x y : IncreasingTuple ℕ r}
    (h : DirectedDrop i x y) :
    (ordinalProductGraph r α).Adj (natTupleToOrdinal hα x) (natTupleToOrdinal hα y) := by
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨j, i, ?_, ?_⟩
  · change (x j : Ordinal.{u}) < (y j : Ordinal.{u})
    exact_mod_cast h.2.2 j hj
  · change (y i : Ordinal.{u}) < (x i : Ordinal.{u})
    exact_mod_cast h.2.1

/-- The manuscript's base 10k+2n, with k represented by the one-based finite index. -/
def alternatingIndex {r : ℕ} (i j : Fin r) (t : ℕ) (k : Fin r) : ℕ :=
  let base := 10 * (k.val + 1) + 2 * (t / 2)
  if t % 2 = 0 then base
  else if k = i then base - 1 else if k = j then base + 3 else base + 1

private theorem alternatingIndex_interval {r : ℕ} (i j : Fin r) (t : ℕ) (k : Fin r) :
    10*(k.val+1)+2*(t/2)-1 ≤ alternatingIndex i j t k ∧
      alternatingIndex i j t k ≤ 10*(k.val+1)+2*(t/2)+3 := by
  unfold alternatingIndex
  dsimp only
  split_ifs <;> constructor <;> omega

/-- The concrete index formula gives an increasing tuple at every time. -/
theorem alternatingIndex_strictMono {r : ℕ} (i j : Fin r) (t : ℕ) :
    StrictMono (alternatingIndex i j t) := by
  intro k l hkl
  have h := (alternatingIndex_interval i j t k).2
  have h' := (alternatingIndex_interval i j t l).1
  have hval : k.val < l.val := hkl
  omega

/-- Follow the same index path inside any actual increasing enumeration of naturals. -/
def alternatingTuple {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (t : ℕ) :
    IncreasingTuple ℕ r :=
  OrderEmbedding.ofStrictMono (fun k ↦ m (alternatingIndex i j t k))
    (m.strictMono.comp (alternatingIndex_strictMono i j t))

private theorem alternatingIndex_even {r : ℕ} (i j : Fin r) (n : ℕ) (k : Fin r) :
    alternatingIndex i j (2*n) k = 10*(k.val+1)+2*n := by
  have hd : (2*n)/2 = n := by omega
  have hm : (2*n)%2 = 0 := by omega
  simp [alternatingIndex, hd, hm]

private theorem alternatingIndex_odd {r : ℕ} (i j : Fin r) (n : ℕ) (k : Fin r) :
    alternatingIndex i j (2*n+1) k =
      if k = i then 10*(k.val+1)+2*n-1
      else if k = j then 10*(k.val+1)+2*n+3 else 10*(k.val+1)+2*n+1 := by
  have hd : (2*n+1)/2 = n := by omega
  simp [alternatingIndex, hd]

private theorem walk_separated {r : ℕ} (m : ℕ ↪o ℕ) (n : ℕ)
    {x y : IncreasingTuple ℕ r} {f g : Fin r → ℕ}
    (hx : ∀ k, x k = m (f k)) (hy : ∀ k, y k = m (g k))
    (hf : ∀ k, 10*(k.val+1)+2*n-1 ≤ f k ∧ f k ≤ 10*(k.val+1)+2*n+3)
    (hg : ∀ k, 10*(k.val+1)+2*n-1 ≤ g k ∧ g k ≤ 10*(k.val+1)+2*n+3)
    (hd : ∀ k, f k ≠ g k) : Separated x y := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hx, hy] at hk
    exact hd k (m.injective hk)
  · intro k l hkl
    have hgap₀ : 10*(k.val+1)+2*n+3 < 10*(l.val+1)+2*n-1 := by omega
    have hgap := m.strictMono hgap₀
    rw [hx, hy, hx, hy]
    apply (max_le (m.monotone (hf k).2) (m.monotone (hg k).2)).trans_lt
    exact hgap.trans_le (le_min (m.monotone (hf l).1) (m.monotone (hg l).1))

/-- The literal path alternates type i with type j at every step. -/
theorem alternatingTuple_steps {r : ℕ} (m : ℕ ↪o ℕ) (i j : Fin r) (hne : i ≠ j) (n : ℕ) :
    DirectedDrop i (alternatingTuple m i j (2*n)) (alternatingTuple m i j (2*n+1)) ∧
      DirectedDrop j (alternatingTuple m i j (2*n+1)) (alternatingTuple m i j (2*n+2)) := by
  let E : Fin r → ℕ := fun k ↦ 10 * (k.val + 1) + 2*n
  let O : Fin r → ℕ := alternatingIndex i j (2*n+1)
  let N : Fin r → ℕ := fun k ↦ E k + 2
  have he (k : Fin r) : alternatingTuple m i j (2*n) k = m (E k) := by
    change m (alternatingIndex i j (2*n) k) = _
    rw [alternatingIndex_even]
  have ho (k : Fin r) : alternatingTuple m i j (2*n+1) k = m (O k) := rfl
  have hn (k : Fin r) : alternatingTuple m i j (2*n+2) k = m (N k) := by
    change m (alternatingIndex i j (2*n+2) k) = _
    rw [show 2*n+2 = 2*(n+1) by omega, alternatingIndex_even]
    congr 1
  have hoi : O i = E i - 1 := by
    simp [O, alternatingIndex_odd, E]
  have hoj : O j = E j + 3 := by
    simp [O, alternatingIndex_odd, E, hne.symm]
  have hok {k} (hki : k ≠ i) (hkj : k ≠ j) : O k = E k + 1 := by
    simp [O, alternatingIndex_odd, E, hki, hkj]
  have hei : O i < E i := by rw [hoi]; dsimp [E]; omega
  have hej : N j < O j := by rw [hoj]; dsimp [N]; omega
  have hFirst (k : Fin r) (hki : k ≠ i) : E k < O k := by
    by_cases hkj : k = j
    · subst k
      rw [hoj]
      omega
    · rw [hok hki hkj]
      omega
  have hSecond (k : Fin r) (hkj : k ≠ j) : O k < N k := by
    by_cases hki : k = i
    · subst k
      rw [hoi]
      dsimp [N]
      omega
    · rw [hok hki hkj]
      dsimp [N]
      omega
  have heBounds (k : Fin r) : 10*(k.val+1)+2*n-1 ≤ E k ∧
      E k ≤ 10*(k.val+1)+2*n+3 := by dsimp [E]; omega
  have hoBounds (k : Fin r) : 10*(k.val+1)+2*n-1 ≤ O k ∧
      O k ≤ 10*(k.val+1)+2*n+3 := by
    simpa only [show (2*n+1)/2 = n by omega] using alternatingIndex_interval i j (2*n+1) k
  have hnBounds (k : Fin r) : 10*(k.val+1)+2*n-1 ≤ N k ∧
      N k ≤ 10*(k.val+1)+2*n+3 := by dsimp [N,E]; omega
  have hNE₁ (k : Fin r) : E k ≠ O k := by
    by_cases hk : k = i
    · subst k
      exact ne_of_gt hei
    · exact ne_of_lt (hFirst k hk)
  have hNE₂ (k : Fin r) : O k ≠ N k := by
    by_cases hk : k = j
    · subst k
      exact ne_of_gt hej
    · exact ne_of_lt (hSecond k hk)
  constructor
  · refine ⟨walk_separated m n he ho heBounds hoBounds hNE₁, ?_, ?_⟩
    · rw [ho, he]
      exact m.strictMono hei
    · intro k hk
      rw [he, ho]
      exact m.strictMono (hFirst k hk)
  · refine ⟨walk_separated m n ho hn hoBounds hnBounds hNE₂, ?_, ?_⟩
    · rw [hn, ho]
      exact m.strictMono hej
    · intro k hk
      rw [ho, hn]
      exact m.strictMono (hSecond k hk)

end OrdinalGraphEmbeddings
