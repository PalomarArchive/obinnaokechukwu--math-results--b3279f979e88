module

public import Mathlib.Algebra.BigOperators.Field
public import GraphSpectrum.Packing.Optimum

@[expose] public section

/-! # Local mass of an optimal packing (§7)

A maximizing packing on a nonempty graph has a tight clique. Any vertex of
that clique has a closed neighborhood of weight at least one.
-/
noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum
variable {F : Graph} {w : F.V → ℝ}
theorem tight_clique (hF : Nonempty F.V) (hw : F.Feasible w) (heq : F.mass w = F.kappa) :
    ∃ C : Finset F.V, F.graph.IsClique C ∧ (∑ x ∈ C, w x) = 1 := by
  let A := (univ : Finset F.V).powerset.filter
    (fun C : Finset F.V => F.graph.IsClique (C : Set F.V))
  have hmem (C : Finset F.V) (hc : F.graph.IsClique C) : C ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hc⟩
  let μ (C : Finset F.V) := ∑ x ∈ C, w x
  obtain ⟨C, hc, hmax⟩ := exists_max_image A μ ⟨∅, by simp [A]⟩
  have hcl := (mem_filter.mp hc).2
  have hp := packing_state.pos hF
  have hpw : 0 < F.mass w := heq.symm ▸ hp
  obtain ⟨x, hx⟩ : ∃ x, 0 < w x := by
    by_contra! h
    exact hpw.not_ge (sum_nonpos fun z _ => h z)
  have hpC : 0 < μ C :=
    (show 0 < μ {x} by simpa [μ] using hx).trans_le (hmax _ (hmem {x} (by simp)))
  have hs : F.Feasible (fun x => w x / μ C) := by
    refine ⟨fun y => div_nonneg (hw.nonneg _) hpC.le, ?_⟩
    intro D hD
    rw [← sum_div, div_le_iff₀ hpC, one_mul]
    exact hmax D (hmem D hD)
  have h := hs.mass_le
  unfold Graph.mass at h
  rw [← sum_div, div_le_iff₀ hpC] at h
  refine ⟨C, hcl, le_antisymm (hw.clique C hcl) ?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact heq.symm.trans_le h

theorem localMass_bounds (hF : Nonempty F.V) (hw : F.Feasible w) (heq : F.mass w = F.kappa) :
    1 ≤ F.localMass w ∧ F.localMass w ≤ F.kappa := by
  constructor
  · obtain ⟨C, hc, hsum⟩ := tight_clique hF hw heq
    have hne : C.Nonempty := by
      by_contra! he
      simp [he] at hsum
    obtain ⟨a, ha⟩ := hne
    have sub : C ⊆ F.closed a := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_cases e : a = y
      · exact .inl e
      · exact .inr (hc ha hy e)
    rw [← hsum]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => hw.nonneg y)).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw.nonneg y)).trans
      hw.mass_le

end GraphSpectrum
