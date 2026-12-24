module
public import Patience.ButsonMinorPointCharacterAbel
public import Patience.ButsonMajorCharacterPrincipal

/-! # Uniform character cancellation into the actual source remainder

Drappeau–Shao (4.4), (4.5) and final signed phase step for degree one.
For a fixed polylogarithmic modulus the coarse finite losses below can
be charged to the quantitative individual character bound. No such
cancellation bound is assumed unconditionally in this module.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Trivial Gauss bound: all actual terms lie on or in the unit circle. -/
theorem smoothDirichletGauss_norm_le_totient {m : ℕ} [NeZero m]
    (a : ZMod m) (χ : DirichletCharacter ℂ m) :
    ‖smoothDirichletGauss m a χ‖≤m.totient := by
  unfold smoothDirichletGauss
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : (ZMod m)ˣ, (1:ℝ) := Finset.sum_le_sum (fun b _ => by
      rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
      exact χ.norm_le_one _)
    _ = _ := by simp [ZMod.card_units_eq_totient]

/-- All true nonprincipal terms in a block, with its actual totient
normalization, are bounded by the number of characters times a common
signed twisted-sum estimate. -/
theorem smoothMajorNonprincipalBlock_norm_le {x y δ B : ℝ} {q a d : ℕ}
    (hB : 0≤B)
    (hχ : ∀ χ : DirichletCharacter ℂ (q/d), χ≠1 →
      ‖smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) (q/d) χ‖≤B) :
    ‖smoothMajorNonprincipalBlock x y δ q a d‖≤(q/d:ℕ)*B := by
  classical
  let m := q/d
  by_cases h : m=0
  · simp [smoothMajorNonprincipalBlock,m,h]
  let _ : NeZero m := ⟨h⟩
  have ht : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)
  let S := (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1
  dsimp only [smoothMajorNonprincipalBlock]
  rw [dite_eq_right (show q/d≠0 from h)]
  change ‖(m.totient:ℂ)⁻¹ *
      ∑ χ ∈ S, smoothDirichletGauss m (a:ZMod m) χ *
        smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) m χ‖≤(m:ℝ)*B
  have hS : S.card≤m.totient := by
    refine (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq ?_
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  have hterm :
      ‖∑ χ ∈ S, smoothDirichletGauss m (a:ZMod m) χ *
        smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) m χ‖ ≤ (m.totient:ℝ)*(m.totient:ℝ)*B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, (m.totient:ℝ)*B := Finset.sum_le_sum (fun χ hmem => by
        rw [norm_mul]
        exact mul_le_mul (smoothDirichletGauss_norm_le_totient _ _)
          (hχ χ (Finset.mem_erase.mp hmem).1) (norm_nonneg _) ht.le)
      _ = (S.card:ℝ)*((m.totient:ℝ)*B) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (show (S.card:ℝ)≤(m.totient:ℝ) by exact_mod_cast hS)
        (mul_nonneg ht.le hB)).trans_eq (by ring)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (m.totient:ℝ)⁻¹*((m.totient:ℝ)*(m.totient:ℝ)*B) :=
      mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr ht.le)
    _ = (m.totient:ℝ)*B := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le m) hB

/-- The actual degree-one nonprincipal remainder after subtracting the
published principal term, conditional only on true signed character sums.
The finite loss q² is deliberately coarse, valid for arbitrary q>0. -/
theorem smoothMajorWave_sub_principal_norm_le {x y δ B : ℝ} {q a : ℕ}
    (hq : 0<q) (hB : 0≤B)
    (hχ : ∀ d : ℕ, d∈q.divisors.filter (smoothDivisorAdmissible y) →
      ∀ χ : DirichletCharacter ℂ (q/d), χ≠1 →
        ‖smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) (q/d) χ‖≤B) :
    ‖smoothCircleWave ⌊x⌋₊ y ((a:ℝ)/q+δ)-smoothMajorSourcePrincipal x y δ q a‖ ≤
      (q:ℝ)^2*B := by
  rw [smoothMajorCharacterWave_split x y δ q a hq,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  let S := q.divisors.filter (smoothDivisorAdmissible y)
  have hsub : S⊆Finset.Icc 1 q := by
    intro d hd
    have hr := (Finset.mem_filter.mp hd).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr,
      Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hr)⟩
  have hCard : S.card≤q := (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  calc
    _ ≤ ∑ _ ∈ S,(q:ℝ)*B := Finset.sum_le_sum (fun d hd =>
      (smoothMajorNonprincipalBlock_norm_le hB (hχ d hd)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q d) hB))
    _ = (S.card:ℝ)*((q:ℝ)*B) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤q by exact_mod_cast hCard)
      (by positivity : 0≤(q:ℝ)*B)).trans_eq (by ring)

end
end Patience.Sharp
