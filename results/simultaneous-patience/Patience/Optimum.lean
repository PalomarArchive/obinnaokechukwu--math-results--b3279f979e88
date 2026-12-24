module

public import Patience.Equalizers
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Attainment and extreme optimal strategies in a finite game

The worst pure reply is continuous on the mixed simplex. Among its
maximizers, a maximizer of the sum of squared coordinates cannot be the
midpoint of two different points on the optimal face.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Worst pure-column payoff to the row player. -/
@[expose] public noncomputable def rowSecurity [Nonempty κ] (G : Matrix ι κ ℝ) (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (x ᵥ* G) j)

public theorem le_rowSecurity_iff [Nonempty κ] (G : Matrix ι κ ℝ) (x : ι → ℝ) (w : ℝ) :
    w ≤ rowSecurity G x ↔ RowGuarantee G x w := by
  simp [rowSecurity, RowGuarantee, Finset.le_inf'_iff]

public theorem continuous_rowSecurity [Nonempty κ] (G : Matrix ι κ ℝ) :
    Continuous (rowSecurity G) := by
  apply Continuous.finset_inf'_apply
  intro j _
  change Continuous (fun x : ι → ℝ => ∑ i, x i * G i j)
  fun_prop

public theorem isCompact_isMixed : IsCompact { x : ι → ℝ | IsMixed x } := by
  have hclosed : IsClosed {x : ι → ℝ | IsMixed x} := by
    have heq : {x : ι → ℝ | IsMixed x} =
        (⋂ i : ι, {x : ι → ℝ | 0 ≤ x i}) ∩ {x : ι → ℝ | ∑ i, x i = 1} := by
      ext x; simp [IsMixed]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) hclosed
  intro x hx
  exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩

private theorem isMixed_nonempty [Nonempty ι] : {x : ι → ℝ | IsMixed x}.Nonempty := by
  classical
  let i := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro j; change 0 ≤ if i = j then (1:ℝ) else 0; split <;> norm_num
  · simp

private noncomputable def sqMass (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem eq_of_midpoint_sqMass_max {u w x : ι → ℝ}
    (hu : sqMass u ≤ sqMass x) (hw : sqMass w ≤ sqMass x)
    (hm : ∀ i, x i = (u i + w i)/2) : u = w := by
  have hid : ∑ i, (u i - w i)^2 = 2 * sqMass u + 2 * sqMass w - 4 * sqMass x := by
    simp only [sqMass, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm]; ring
  have hz : ∑ i, (u i - w i)^2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext i
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    sq_nonneg (u j - w j))).mp hz i (Finset.mem_univ i)
  nlinarith [sq_nonneg (u i - w i)]

/-- The finite row LP attains its optimum at a distribution which is not
the midpoint of distinct feasible points at that optimal guarantee. -/
public theorem exists_extreme_row_optimum [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) :
    ∃ x v, IsMixed x ∧ RowGuarantee G x v ∧
      (∀ y w, IsMixed y → RowGuarantee G y w → w ≤ v) ∧
      (∀ u w, IsMixed u → RowGuarantee G u v → IsMixed w → RowGuarantee G w v →
        (∀ i, x i = (u i + w i)/2) → u = w) := by
  obtain ⟨y, hy, hmax⟩ := isCompact_isMixed.exists_isMaxOn isMixed_nonempty
    (continuous_rowSecurity G).continuousOn
  let v := rowSecurity G y
  let F : Set (ι → ℝ) := {z | IsMixed z} ∩ {z | v ≤ rowSecurity G z}
  have hF : IsCompact F := isCompact_isMixed.inter_right
    (isClosed_le continuous_const (continuous_rowSecurity G))
  have hne : F.Nonempty := ⟨y, hy, (le_rfl : v ≤ rowSecurity G y)⟩
  obtain ⟨x, hx, hxmax⟩ := hF.exists_isMaxOn hne
    (f := sqMass) (by unfold sqMass; fun_prop)
  refine ⟨x, v, hx.1, (le_rowSecurity_iff G x v).1 hx.2, ?_, ?_⟩
  · intro z w hz hw
    exact ((le_rowSecurity_iff G z w).2 hw).trans (hmax hz)
  · intro u w hu hru hw hrw hm
    exact eq_of_midpoint_sqMass_max (hxmax ⟨hu, (le_rowSecurity_iff G u v).2 hru⟩)
      (hxmax ⟨hw, (le_rowSecurity_iff G w v).2 hrw⟩) hm

end Patience
