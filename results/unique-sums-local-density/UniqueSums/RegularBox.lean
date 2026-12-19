module

public import UniqueSums.DifferenceWindow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! # A product of regular shells for the other coordinates (Lemma 3.1). -/
namespace UniqueSums
open scoped BigOperators Classical

noncomputable def regWindow (A : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊2*x⌋₊+1)).filter (fun z => z ∈ A ∧ x ≤ (z:ℝ) ∧ (z:ℝ) < 2*x)

theorem regular_boxes {r : ℕ} (hr : 2 ≤ r) {A : Fin r → Set ℕ} {α : Fin r → ℝ}
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = 1) (hreg : Regular A α) (i : Fin r) :
    ∃ d > (0:ℝ), ∃ n₀ : ℕ, ∃ box : ℕ → Finset (Fin r → ℕ),
    ∀ n ≥ n₀, 0<n ∧ d*(2:ℝ)^((1-α i)*n) ≤ (box n).card ∧
    ∀ v ∈ box n, v i=0 ∧ (∀ j ≠ i, v j ∈ A j) ∧
      2^(n-1) ≤ othersSum i v ∧ othersSum i v < 2^n := by
  classical
  choose c hc C hC X hX using hreg
  let E := Finset.univ.erase i
  have hEc : E.card = r-1 := by simp [E]
  have hEn : E.Nonempty := Finset.card_pos.mp (by rw [hEc]; omega)
  let b := 1/(2*(E.card:ℝ))
  have hepos : 0 < (E.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hEn
  have hb : 0 < b := by dsimp [b]; positivity
  let w n := b*(2:ℝ)^n
  let q (n : ℕ) (j : Fin r) := if j=i then ({0}:Finset ℕ) else regWindow (A j) (w n)
  let box n := Fintype.piFinset (q n)
  let d := ∏ j ∈ E, (c j * b^(α j))
  have hd : 0 < d := Finset.prod_pos (fun j _ => mul_pos (hc j) (Real.rpow_pos_of_pos hb _))
  let U := ∑ j : Fin r, |X j|
  have hU (j : Fin r) : X j ≤ U := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |X j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (U/b) (by norm_num : 1<(2:ℝ))
  refine ⟨d,hd,m+1,box,?_⟩
  intro n hn
  have hnp : 0 < n := by omega
  have hx (j : Fin r) : X j ≤ w n := by
    have h0 := (div_lt_iff₀ hb).mp hm
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show m≤n by omega)) hb.le
    exact (hU j).trans (by dsimp [w]; linarith)
  have hesa : ∑ j ∈ E, α j = 1-α i := by
    have h := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
    change (∑ j ∈ E, α j) + α i = _ at h; linarith
  have hcbox : (box n).card = ∏ j ∈ E, (regWindow (A j) (w n)).card := by
    rw [show box n = Fintype.piFinset (q n) from rfl, Fintype.card_piFinset,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [q,↓reduceIte,Finset.card_singleton,mul_one]
    apply Finset.prod_congr rfl
    intro j hj; simp [Finset.ne_of_mem_erase hj]
  refine ⟨hnp,?_,?_⟩
  · rw [hcbox,Nat.cast_prod]
    have hww : 0 < (2:ℝ)^n := by positivity
    have hprod : ∏ j ∈ E, ((2:ℝ)^n)^(α j) = 2^((1-α i)*n) := by
      rw [←Real.rpow_sum_of_nonneg hww.le (fun j _ => (hα j).le),hesa,
        ← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
    rw [←hprod,show d = _ from rfl,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro j _; exact mul_nonneg (mul_nonneg (hc j).le (Real.rpow_nonneg hb.le _))
          (Real.rpow_nonneg hww.le _)
    · intro j _
      have hh := (hX j (w n) (hx j)).1
      change c j * (b*(2:ℝ)^n)^(α j) ≤ ((regWindow (A j) (w n)).card:ℝ) at hh
      rwa [Real.mul_rpow hb.le hww.le,←mul_assoc] at hh
  · intro v hv
    have hall := Fintype.mem_piFinset.mp hv
    have hvi : v i=0 := by simpa [q] using hall i
    have hh (j : Fin r) (hj : j≠i) : v j ∈ A j ∧ w n ≤ (v j:ℝ) ∧ (v j:ℝ) < 2*w n := by
      have h : v j ∈ regWindow (A j) (w n) := by simpa [q,hj] using hall j
      exact (Finset.mem_filter.mp h).2
    refine ⟨hvi,fun j hj => (hh j hj).1,?_,?_⟩
    · have lo := Finset.sum_le_sum (s := E) (f := fun _ => w n) (g := fun j => (v j:ℝ))
                  (fun j hj => (hh j (Finset.ne_of_mem_erase hj)).2.1)
      rw [Finset.sum_const,nsmul_eq_mul] at lo
      have hs' : (E.card:ℝ) * w n = 2^(n-1) := by
        have hp : (2:ℝ)^n = 2^(n-1)*2 := by rw [←pow_succ]; congr 1; omega
        dsimp [w,b]; rw [hp]; field_simp
      rw [hs'] at lo
      exact_mod_cast lo
    · have up := Finset.sum_lt_sum_of_nonempty hEn (f := fun j => (v j:ℝ)) (g := fun _ => 2*w n)
                    (fun j hj => (hh j (Finset.ne_of_mem_erase hj)).2.2)
      rw [Finset.sum_const,nsmul_eq_mul] at up
      have hs' : (E.card:ℝ) * (2*w n) = 2^n := by dsimp [w,b]; field_simp
      rw [hs'] at up
      exact_mod_cast up

end UniqueSums
