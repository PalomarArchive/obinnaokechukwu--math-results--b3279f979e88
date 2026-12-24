module
public import Patience.PrimitiveRows

/-! # Compressing a collection of exceptional rows or columns -/

namespace Patience.Primitive

open Matrix

/-- An actual grid matrix together with an embedding preserving the old inverse
and the exact number of extra positions. -/
public structure GridExtension {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (q : ℤ) (extra : ℕ) where
  Target : Type
  [finiteTarget : Fintype Target]
  [eqTarget : DecidableEq Target]
  inject : n ↪ Target
  G : Matrix Target Target ℤ
  count : Fintype.card Target = Fintype.card n + extra
  detG : G.det = 1
  grid : ∀ x y, 0 ≤ G x y ∧ G x y ≤ q
  inverse : ∀ x y, G⁻¹ (inject x) (inject y) = A⁻¹ x y

attribute [instance] GridExtension.finiteTarget GridExtension.eqTarget

private theorem compress_batch (k b : ℕ) (hb : 0 < b) (q : ℤ) (hq : 1 ≤ q) :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (s : Finset n),
    s.card = k → A.det = 1 →
    (∀ x ∈ s, ∀ y, (A x y).natAbs < 2^b) →
    (∀ x ∉ s, ∀ y, 0 ≤ A x y ∧ A x y ≤ q) →
    Nonempty (GridExtension A q (k*(1+4*b))) := by
  induction k with
  | zero =>
    intro n fn dn A s hs hA _ hgood
    have hnil := Finset.card_eq_zero.mp hs
    exact ⟨⟨n, Function.Embedding.refl n, A, by simp, hA,
      fun x y => hgood x (by simp [hnil]) y, fun _ _ => rfl⟩⟩
  | succ k ih =>
    intro n fn dn A s hs hA hbad hgood
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨G, hG, hinv, hold, hright, hbot⟩ := compress_row A i b (hbad i hi) hA
    let f : n ↪ n ⊕ Wires b := Function.Embedding.inl
    let t := (s.erase i).map f
    have ht : t.card = k := by
      change ((s.erase i).map f).card = k
      rw [Finset.card_map, Finset.card_erase_of_mem hi, hs]; omega
    have hmem (x : n) : Sum.inl x ∈ t ↔ x ≠ i ∧ x ∈ s := by
      change f x ∈ (s.erase i).map f ↔ _
      simp
    have hgbl (x : ℤ) (hx : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ q := by rcases hx with rfl|rfl <;> omega
    have hbbl (x : ℤ) (hx : x = 0 ∨ x = 1) : x.natAbs < 2^b := by
      have hl := Nat.one_lt_pow (by omega : b ≠ 0) (by decide : 1 < 2)
      rcases hx with rfl|rfl
      · simpa only [Int.natAbs_zero] using Nat.zero_lt_of_lt hl
      · exact hl
    have hbad' : ∀ x ∈ t, ∀ y, (G x y).natAbs < 2^b := by
      intro x hx y
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
      change (G (Sum.inl a) y).natAbs < _
      cases y with
      | inl j => simpa [hold, hne] using hbad a hm j
      | inr j => exact hbbl _ (hright _ _)
    have hgood' : ∀ x ∉ t, ∀ y, 0 ≤ G x y ∧ G x y ≤ q := by
      rintro (x|x) hx y
      · cases y with
        | inl j =>
          by_cases e : x = i
          · simp [hold, e]; omega
          · have hn : x ∉ s := fun h => hx ((hmem x).2 ⟨e,h⟩)
            simpa [hold, e] using hgood x hn j
        | inr j => exact hgbl _ (hright _ _)
      · exact hgbl _ (hbot _ _)
    obtain ⟨ext⟩ := ih G t ht hG hbad' hgood'
    refine ⟨⟨ext.Target, f.trans ext.inject, ext.G, ?_, ext.detG, ext.grid, ?_⟩⟩
    · rw [ext.count, Fintype.card_sum, card_wires]; ring
    · intro x y
      exact (ext.inverse (f x) (f y)).trans (congrFun (congrFun hinv x) y)

/-- Compress every exceptional row, with at most the stated common bit bound per row. -/
public theorem compress_rows {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (s : Finset n) (q : ℤ) (b : ℕ)
    (hq : 1 ≤ q) (hb : 0 < b) (hA : A.det = 1)
    (hbad : ∀ x ∈ s, ∀ y, (A x y).natAbs < 2^b)
    (hgood : ∀ x ∉ s, ∀ y, 0 ≤ A x y ∧ A x y ≤ q) :
    Nonempty (GridExtension A q (s.card*(1+4*b))) :=
  compress_batch s.card b hb q hq A s rfl hA hbad hgood

/-- Column form by transposition, preserving the full original inverse, not just its norm. -/
public theorem compress_columns {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (s : Finset n) (q : ℤ) (b : ℕ)
    (hq : 1 ≤ q) (hb : 0 < b) (hA : A.det = 1)
    (hbad : ∀ y ∈ s, ∀ x, (A x y).natAbs < 2^b)
    (hgood : ∀ y ∉ s, ∀ x, 0 ≤ A x y ∧ A x y ≤ q) :
    Nonempty (GridExtension A q (s.card*(1+4*b))) := by
  obtain ⟨e⟩ := compress_rows Aᵀ s q b hq hb (by simpa) hbad hgood
  refine ⟨⟨e.Target, e.inject, e.Gᵀ, e.count, by simpa using e.detG, fun x y => e.grid y x, ?_⟩⟩
  intro x y
  simpa only [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] using (e.inverse y x)

end Patience.Primitive
