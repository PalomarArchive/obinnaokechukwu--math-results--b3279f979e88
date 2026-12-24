module
public import Patience.ButsonMinorMomentDavenportWeight

/-! The exact harmonic factor in the variable-prefix rational
bilinear estimate. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem nonzero_residue_vals {L : ℕ} [NeZero L] :
    ((univ : Finset (ZMod L)).erase 0).image ZMod.val = Ico 1 L := by
  ext j
  constructor
  · intro hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    have hn := (mem_erase.mp hr).1
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun hz => hn ((ZMod.val_eq_zero r).mp hz)), ZMod.val_lt r⟩
  · intro hj
    obtain ⟨hj1,hjL⟩ := mem_Ico.mp hj
    have h := ZMod.val_natCast_of_lt hjL
    refine mem_image.mpr ⟨(j:ZMod L),mem_erase.mpr ⟨?_,mem_univ _⟩,h⟩
    intro he
    have hz := (ZMod.val_eq_zero (j:ZMod L)).mpr he
    omega

private theorem harmonic_reflect_residue {L : ℕ} [NeZero L] :
    (∑ r∈(univ : Finset (ZMod L)).erase 0, 1/((L:ℝ)-r.val)) =
      ∑ r∈(univ : Finset (ZMod L)).erase 0, 1/(r.val:ℝ) := by
  classical
  let S : Finset (ZMod L) := univ.erase 0
  change (∑ r∈S, 1/((L:ℝ)-r.val)) = ∑ r∈S, 1/(r.val:ℝ)
  have hm (r : ZMod L) (hr : r∈S) : -r∈S :=
    mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hr).1,mem_univ _⟩
  refine sum_bij' (fun r _ => -r) (fun r _ => -r) hm hm (fun r _ => neg_neg r)
    (fun r _ => neg_neg r) (fun r hr => ?_)
  let : NeZero r := ⟨(mem_erase.mp hr).1⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt r).le]

/-- The total completion weight has the true harmonic-size bound. -/
theorem davenportPrefixWeight_sum_le {L H : ℕ} [NeZero L] (hH : H≤L) :
    (∑ r : ZMod L, davenportPrefixWeight H r) ≤
      1+2*∑ j∈Ico 1 L, 1/(j:ℝ) := by
  classical
  let S : Finset (ZMod L) := univ.erase 0
  have he : (∑ r∈S, 1/(r.val:ℝ)) = ∑ j∈Ico 1 L, 1/(j:ℝ) := by
    rw [←nonzero_residue_vals (L:=L),Finset.sum_image]
    exact fun _ _ _ _ h => ZMod.val_injective L h
  have hz : davenportPrefixWeight H (0:ZMod L)≤1 := by
    simpa using davenportPrefixWeight_le hH (0:ZMod L)
  have hsum :
      (∑ r∈S, davenportPrefixWeight H r) ≤
        ∑ r∈S, (1/(r.val:ℝ)+1/((L:ℝ)-r.val)) := by
    refine sum_le_sum (fun r hr => ?_)
    have hne := (mem_erase.mp hr).1
    have hw := davenportPrefixWeight_le hH r
    rw [ite_eq_right hne] at hw
    have hval : 0<(r.val:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun hz => hne ((ZMod.val_eq_zero r).mp hz))
    have hlt : (r.val:ℝ)<L := by exact_mod_cast ZMod.val_lt r
    by_cases h : (r.val:ℝ)≤L-r.val
    · rw [min_eq_left h] at hw
      exact hw.trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right (le_of_not_ge h)] at hw
      exact hw.trans (le_add_of_nonneg_left (by positivity))
  have hs : (univ : Finset (ZMod L)) = insert 0 S := (insert_erase (mem_univ _)).symm
  have hS : (0:ZMod L)∉S := notMem_erase _ _
  rw [hs,sum_insert hS]
  refine (add_le_add hz hsum).trans_eq ?_
  rw [sum_add_distrib,harmonic_reflect_residue,he]
  ring

/-- Fully explicit Davenport-type rational bilinear upper bound for
variable prefixes, with a finite harmonic factor and genuine block
L² energy. No envelope, geometric, or orthogonality premise is assumed. -/
theorem davenportVariableRows_harmonic {q L : ℕ} [NeZero q] [NeZero L]
    (u : (ZMod q)ˣ) (M H : ℕ) (hH : H≤L) (A : ℕ → ℕ)
    (hA : ∀ m∈range M, A m≤H) (b : ℕ → ℂ) :
    (∑ m∈range M, ‖davenportBlockWave u (A m) b m‖) ≤
      (1+2*∑ j∈Ico 1 L, 1/(j:ℝ)) *
        Real.sqrt ((M:ℝ)*((M/q+1:ℕ):ℝ)*q*((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2)) :=
  (davenportVariableRows_le u M H hH A hA b).trans
    (mul_le_mul_of_nonneg_right (davenportPrefixWeight_sum_le hH) (Real.sqrt_nonneg _))

end
end Patience.Sharp
