module
public import Patience.PrimitiveFixedColumns
public import Patience.OrdersProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive and unimodular matrix lemmas of §4

These corollaries accept a supplied, possibly unnormalized, Hadamard sign table
and state both estimates with the manuscript's unpadded logarithms. -/

namespace Patience.Primitive
open Matrix Real

private theorem log_two_lower : (1 / 2 : ℝ) ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

private theorem log_double_le {x : ℝ} (hx : 2 ≤ x) : log (2 * x) ≤ 2 * log x := by
  have hx' : 0 < x := by linarith
  rw [log_mul two_ne_zero hx'.ne']
  linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) hx]

/-- The source primitive lemma, for any supplied Hadamard sign table, with
the wide alphabet restricted to the literal final 65 columns. -/
public theorem primitive_matrix_of_sign_orth :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ H : ℕ, 65 ≤ H ∧ ∀ h q : ℕ, H ≤ h → 0 < q →
      log (q : ℝ) ≤ h → ∀ S : Matrix (Fin h) (Fin h) ℤ,
      (∀ i j, S i j = 1 ∨ S i j = -1) → Sᵀ * S = (h : ℤ) • 1 →
      ∃ B : Matrix (Fin h) (Fin (h + 1)) ℤ,
        Finset.univ.gcd (minor B) = 1 ∧
        (∀ j : Fin (h + 1), j.val < h - 64 → ∀ i, 0 ≤ B i j ∧ B i j ≤ (q : ℤ)) ∧
        (∀ j : Fin (h + 1), h - 64 ≤ j.val → ∀ i, 0 ≤ B i j ∧ B i j < (h : ℤ)^20) ∧
        (B.submatrix id Fin.castSucc).det ≠ 0 ∧
        Upper.phi q h - D * log (h : ℝ) * log ((h : ℝ) * q) ≤
          log |((B.submatrix id Fin.castSucc).det : ℝ)| := by
  obtain ⟨D, hD, H, hH⟩ := primitive_matrix_last65
  refine ⟨4 * D, by positivity, max 65 H, le_max_left .., ?_⟩
  intro h q hh hq hl S hs ho
  have h65 : 65 ≤ h := (le_max_left ..).trans hh
  have hp : 0 < h := by omega
  have hav := Orders.available_of_sign_orth (Fintype.card_fin h) S ⟨0, hp⟩ hs (by simpa using ho)
  obtain ⟨B, hgcd, hsmall, hwide, hn, hv⟩ :=
    hH h q ((le_max_right ..).trans hh) hp hav hq hl
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hhq' : (2 : ℝ) ≤ (h : ℝ) * q := hh'.trans (le_mul_of_one_le_right (by positivity) hq')
  have hnon : 0 ≤ log (2 * (h : ℝ) * q) := by
    rw [mul_assoc]
    exact log_nonneg (by linarith only [hhq'])
  have hprod := mul_le_mul (log_double_le hh')
    (by simpa only [mul_assoc] using log_double_le hhq') hnon
    (mul_nonneg (by norm_num) (log_nonneg (by linarith only [hh'])))
  have hmul := mul_le_mul_of_nonneg_left hprod hD
  refine ⟨B, hgcd, hsmall, hwide, hn, le_trans ?_ hv⟩
  calc
    _ = Upper.phi q h - D * (2 * log (h : ℝ) * (2 * log ((h : ℝ) * q))) := by ring
    _ ≤ _ := by
      rw [mul_assoc D (log (2 * (h : ℝ))) (log (2 * (h : ℝ) * q))]
      exact sub_le_sub_left hmul _

private theorem width_le_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow] at hlog
  have hhalf := log_two_lower.trans (log_le_log (by norm_num : (0 : ℝ) < 2) hn')
  have hm := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))
  push_cast
  linarith only [hlog, hm, hhalf]

/-- The source unimodular completion lemma with both exact determinant one and
an attained maximum absolute inverse entry. -/
public theorem unimodular_grid_of_sign_orth :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ H : ℕ, ∀ h q : ℕ, H ≤ h → 0 < q →
      log (q : ℝ) ≤ h → ∀ S : Matrix (Fin h) (Fin h) ℤ,
      (∀ i j, S i j = 1 ∨ S i j = -1) → Sᵀ * S = (h : ℤ) • 1 →
      ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (A : Matrix m m ℤ) (a b : m),
        h ≤ Fintype.card m ∧ (Fintype.card m : ℝ) ≤ h + C * log ((h : ℝ) * q) ∧
        A.det = 1 ∧ (∀ i j, 0 ≤ A i j ∧ A i j ≤ (q : ℤ)) ∧
        (∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) ∧
        Upper.phi q h - D * log (h : ℝ) * log ((h : ℝ) * q) ≤
          log |((A⁻¹ a b : ℤ) : ℝ)| := by
  classical
  obtain ⟨D, hD, H, hH65, hH⟩ := primitive_matrix_of_sign_orth
  refine ⟨23000, D, by norm_num, hD, H, ?_⟩
  intro h q hh hq hl S hs ho
  have h65 := hH65.trans hh
  have hp : 0 < h := by omega
  obtain ⟨B, hgcd, hsmall, hwide, hn, hv⟩ := hH h q hh hq hl S hs ho
  let e : Fin 65 ↪ Fin (h + 1) :=
    ⟨fun j => ⟨h - 64 + j.val, by have := j.isLt; omega⟩,
      fun i j hij => Fin.ext (by have hj := congrArg Fin.val hij; dsimp at hj; omega)⟩
  let s := Finset.univ.map e
  have hmem (j : Fin (h + 1)) : j ∈ s ↔ h - 64 ≤ j.val := by
    constructor
    · intro hj
      obtain ⟨k, -, he⟩ := Finset.mem_map.mp hj
      have he' : h - 64 + k.val = j.val := congrArg Fin.val he
      omega
    · intro hj
      have hj' := j.isLt
      refine Finset.mem_map.mpr ⟨⟨j.val - (h - 64), by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by change h - 64 + (j.val - (h - 64)) = j.val; omega)
  have hcard : s.card = 65 := by simp [s]
  obtain ⟨m, mf, md, A, hm, hd, hg, i, hi⟩ := grid_inverse_of_primitive hp hq B s hgcd
    (fun j hj => hwide j ((hmem j).mp hj))
    (fun j hj => hsmall j (by have := mt (hmem j).mpr hj; omega))
  let _ : Nonempty m := ⟨i⟩
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun z : m × m => |A⁻¹ z.1 z.2|)
    Finset.univ_nonempty
  have hmax' (a b : m) : |A⁻¹ a b| ≤ |A⁻¹ p.1 p.2| := hmax (a,b) (Finset.mem_univ _)
  refine ⟨m, mf, md, A, p.1, p.2, by omega, ?_, hd, hg, hmax', hv.trans ?_⟩
  · have hmul : 2 ≤ h * q := (show 2 ≤ h by omega).trans (Nat.le_mul_of_pos_right _ hq)
    have hb := width_le_log hmul
    have hlo := log_two_lower.trans (log_le_log (by norm_num)
      (show (2 : ℝ) ≤ ((h * q : ℕ) : ℝ) by exact_mod_cast hmul))
    have hbN := overhead_65 (h := h) (q := q) hp hq hcard.le
    have hmN : Fintype.card m ≤ h + 1 + 66 * (5 + 84 * (Nat.log 2 (h * q) + 1)) :=
      hm.le.trans (Nat.add_le_add_left hbN _)
    have hmR := (Nat.cast_le (α := ℝ)).2 hmN
    push_cast at hmR hlo hb
    linarith only [hmR, hlo, hb]
  · have hpos : 0 < |((B.submatrix id Fin.castSucc).det : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast hn)
    apply log_le_log hpos
    rw [← hi]
    exact_mod_cast hmax' i i

end Patience.Primitive
