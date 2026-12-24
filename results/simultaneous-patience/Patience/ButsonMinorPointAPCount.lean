module
public import Patience.ButsonMinorPointProgression
public import Mathlib.Data.ZMod.Basic

/-! # Elementary first-crossing bound for a smooth short progression

Harper §2.1, Smooth Numbers Result 3, extracts a smooth left factor by a first crossing then
counts right factors in a single progression. Keeping all the slots
rather than imposing the rough-number condition gives exactly the
intermediate harmonic bound, before the use of Smooth Numbers Result 2. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- A factor of a product in a reduced class is invertible modulo q. -/
private theorem coprime_left_of_modEq {a q m n : ℕ} (ha : a.Coprime q)
    (h : m*n ≡ a [MOD q]) : m.Coprime q := by
  have he := (ZMod.natCast_eq_natCast_iff (m*n) a q).2 h
  rw [Nat.cast_mul] at he
  have hu := (ZMod.isUnit_iff_coprime a q).2 ha
  rw [← he] at hu
  exact (ZMod.isUnit_iff_coprime m q).1 (isUnit_of_mul_isUnit_left hu)

/-- Actual smooth terms in the interval and reduced progression, with
the ambient cutoff X retained. -/
def minorSmoothProgression (X : ℕ) (y B Z : ℝ) (a q : ℕ) : Finset ℕ :=
  (friables X y).filter (fun n => B≤(n:ℝ) ∧ (n:ℝ)≤B+Z ∧ n ≡ a [MOD q])

/-- The elementary bound counting only the available arithmetic-
progression slots after unique first-crossing factorization. -/
theorem minorSmoothProgression_card_le_sum (X : ℕ) {a q : ℕ} {y B Z T : ℝ}
    (hq : 0<q) (ha : a.Coprime q) (hZ : 0≤Z) (hT : 1≤T) (hBT : T<B) :
    ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
      (∑ m ∈ (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)),
        (Z/((m:ℝ)*(q:ℝ))+1)) := by
  classical
  let f (z : ℕ) : ℝ := if (z:ℝ)≤B+Z ∧ z ≡ a [MOD q] then 1 else 0
  let row (m : ℕ) := (range (X+1)).filter (fun n : ℕ =>
    B≤((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ)≤B+Z ∧ m*n ≡ a [MOD q])
  have hcount : ((minorSmoothProgression X y B Z a q).card:ℝ) =
      ∑ w ∈ minorOrderedPairs X y B T, f (w.1*w.2) := by
    rw [minorOrderedPairs_sum X y B T hT hBT]
    simp [minorSmoothProgression, f, Finset.filter_filter]
  have hleft (w : ℕ×ℕ) (hw : w∈minorOrderedPairs X y B T) :
      w.1∈friables ⌊T*y⌋₊ y := by
    obtain ⟨_,hm,hy⟩ := mem_friables_iff.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
    exact mem_friables_iff.mpr ⟨Nat.le_floor (minorOrderedPairs_left_le hT hw),hm,hy⟩
  have hrow (m : ℕ) : (row m).card = 0 ∨ (row m).Nonempty := by
    by_cases h : (row m).Nonempty
    · exact Or.inr h
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
  let L := (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ))
  calc
    _ = ∑ w ∈ (minorOrderedPairs X y B T).filter
          (fun w => ((w.1*w.2:ℕ):ℝ)≤B+Z ∧ w.1*w.2 ≡ a [MOD q]), (1:ℝ) := by
      rw [hcount]
      exact (Finset.sum_filter ..).symm
    _ ≤ ∑ w ∈ L ×ˢ range (X+1), (if w.2∈row w.1 then (1:ℝ) else 0) := by
      let D := (minorOrderedPairs X y B T).filter
        (fun w => ((w.1*w.2:ℕ):ℝ)≤B+Z ∧ w.1*w.2 ≡ a [MOD q])
      change (∑ w ∈ D, (1:ℝ)) ≤ _
      calc
        _ = ∑ w ∈ D, (if w.2∈row w.1 then (1:ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro w hw
          obtain ⟨hp,hu,hr⟩ := Finset.mem_filter.mp hw
          obtain ⟨hxy,hb,_,_⟩ := Finset.mem_filter.mp hp
          rw [ite_eq_left]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_friables_iff.mp
              (Finset.mem_product.mp hxy).2).1),
              by exact_mod_cast hb,hu,hr⟩
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            obtain ⟨hp,_⟩ := Finset.mem_filter.mp hw
            obtain ⟨hxy,_,_,_,hlt,_,_⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hleft w hp,hlt⟩,
              Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_friables_iff.mp
                (Finset.mem_product.mp hxy).2).1)⟩
          · intro w _ _
            split_ifs <;> positivity
    _ = ∑ m ∈ L, ((row m).card:ℝ) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      let P (n : ℕ) : Prop :=
        B≤((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ)≤B+Z ∧ m*n ≡ a [MOD q]
      calc
        _ = ∑ n ∈ range (X+1), (if P n then (1:ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro n hn
          have he : n∈row m ↔ P n := by exact Finset.mem_filter.trans (and_iff_right hn)
          simp only [he]
        _ = _ := by rw [← Finset.sum_filter]; simp [row,P]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have hTm := (Finset.mem_filter.mp hm).2
      have h0m : 0<m := by exact_mod_cast (show (0:ℝ)<m by linarith)
      have h0q : (0:ℝ)<q := by exact_mod_cast hq
      rcases hrow m with hz | ⟨n,hn⟩
      · rw [hz,Nat.cast_zero]
        positivity
      · have hcop := coprime_left_of_modEq ha (Finset.mem_filter.mp hn).2.2.2
        exact minorProgression_card_le_mul (row m) hq h0m hcop hZ
          (fun k hk => ⟨(Finset.mem_filter.mp hk).2.1,(Finset.mem_filter.mp hk).2.2.1⟩)
          (fun k hk => (Finset.mem_filter.mp hk).2.2.2)

/-- Harper's intermediate bound 2Z/q times the actual harmonic sum
over the source range after dropping the two optional left filters. -/
theorem minorSmoothProgression_card_le_harmonic (X : ℕ) {a q : ℕ} {y B Z T : ℝ}
    (hq : 0<q) (ha : a.Coprime q) (hZ : 0≤Z) (hT : 1≤T) (hBT : T<B)
    (hTy : T*y≤Z/(q:ℝ)) :
    ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
      (2*Z/(q:ℝ))*(∑ m ∈ (friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)),
        1/(m:ℝ)) := by
  classical
  have h0q : (0:ℝ)<q := by exact_mod_cast hq
  refine (minorSmoothProgression_card_le_sum X hq ha hZ hT hBT).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hmS, hTm⟩ := Finset.mem_filter.mp hm
  have h0m : (0:ℝ)<m := by linarith
  have hmq : (m:ℝ)*(q:ℝ)≤Z := by
    apply (le_div_iff₀ h0q).1
    exact (Nat.le_floor_iff (by positivity : 0≤Z/(q:ℝ))).mp
      ((mem_friables_iff.mp hmS).1.trans (Nat.floor_mono hTy))
  have hone : (1:ℝ)≤Z/((m:ℝ)*(q:ℝ)) := by
    apply (le_div_iff₀ (mul_pos h0m h0q)).2
    simpa using hmq
  have he : (2*Z/(q:ℝ))*(1/(m:ℝ))=2*(Z/((m:ℝ)*(q:ℝ))) := by
    field_simp
  rw [he]
  linarith

/-- The literal threshold Z/(qy) in the published intermediate
reduced-class bound. The lower endpoint B is allowed to be real. -/
theorem minorSmoothProgression_card_le_harper (X : ℕ) {a q : ℕ} {y B Z : ℝ}
    (hq : 0<q) (ha : a.Coprime q) (hy : 0<y)
    (hZ : (q:ℝ)*y≤Z) (hB : Z/((q:ℝ)*y)<B) :
    ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
      (2*Z/(q:ℝ))*(∑ m ∈ (friables ⌊Z/(q:ℝ)⌋₊ y).filter
        (fun m : ℕ => Z/((q:ℝ)*y)<(m:ℝ)), 1/(m:ℝ)) := by
  have h0q : (0:ℝ)<q := by exact_mod_cast hq
  have h0qy := mul_pos h0q hy
  have hT : 1≤Z/((q:ℝ)*y) := by
    apply (le_div_iff₀ h0qy).2
    simpa using hZ
  have he : Z/((q:ℝ)*y)*y=Z/(q:ℝ) := by field_simp
  simpa only [he] using minorSmoothProgression_card_le_harmonic X hq ha
    (h0qy.le.trans hZ) hT hB he.le

end
end Patience.Sharp
