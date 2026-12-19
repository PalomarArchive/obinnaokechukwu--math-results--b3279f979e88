module

public import WienerOrientations.Subdivision

@[expose] public section

/-! Corollary 6.2: the coloring, girth, threshold, and sizes of the reduction. -/
namespace WienerOrientations

open Finset
noncomputable section
variable {V E W : Type*} {H : SimpleGraph V} {e : EdgeNames H E}
    {G : SimpleGraph W} {s : E → ℕ}

namespace Subdivision

/-- Old vertices use color 0. Within each private path, its internal vertices
alternate between colors 1 and 2. -/
def tint : Vertices V s → Fin 3
  | .inl _ => 0
  | .inr ⟨_, i⟩ => ⟨1 + i.val % 2, by omega⟩

theorem three_colorable (p : Subdivision e s G) (hs : ∀ a, 3 ≤ s a) :
    G.Colorable 3 := by
  let f := Equiv.ofBijective p.locate p.locate_bijective
  let c (x : W) := tint (f.symm x)
  have along (a : E) (i : ℕ) (hi : i ≤ s a) :
      c (p.step a i) = tint (point e s a i) := by
    rw [← p.locate_point a i hi]
    exact congrArg tint (f.symm_apply_apply (point e s a i))
  have edge (a : E) (i : ℕ) (hi : i < s a) :
      c (p.step a i) ≠ c (p.step a (i+1)) := by
    rw [along a i hi.le, along a _ hi]
    have h := hs a
    by_cases hz : i = 0
    · subst i
      simp [point, tint, show 1 < s a by omega]
    rw [point_inner (by omega) hi]
    by_cases hn : i+1 < s a
    · rw [point_inner (by omega) hn]
      intro he
      have := congrArg Fin.val he
      change 1 + (i-1) % 2 = 1 + (i+1-1) % 2 at this
      omega
    · simp [point, hn, tint, Fin.ext_iff]
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y h
  obtain ⟨a, i, hi, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (p.edges x y).mp h
  · exact edge a i hi
  · exact (edge a i hi).symm

end Subdivision

variable [Fintype V] [Fintype E] [Fintype W]

theorem cut_decision {H : SimpleGraph V} (e : EdgeNames H E)
    (g s : ℕ) (_hg : 3 ≤ g) (hs : 3 ≤ s) (ht : Odd s) (hl : g ≤ 3*s)
    (G : SimpleGraph W) (sub : Subdivision e (fun _ => s) G) (K : ℤ) :
    G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧
      ((minimum G : ℤ) ≤ s * (Fintype.card E : ℤ) + 2 * ((Fintype.card E : ℤ) - K) ↔
        K ≤ (maxCut e : ℤ)) := by
  refine ⟨sub.three_colorable fun _ => hs, ?_, ?_⟩
  · exact (ENat.natCast_le_natCast.mpr hl).trans (sub.cycle_bound hs fun _ => le_rfl)
  · rw [odd_subdivision e (fun _ => s) (fun _ => ⟨hs, ht⟩) G sub]
    have hm : maxCut e ≤ Fintype.card E := Subdivision.maxCut_le e
    simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_comm _ s]
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hm]
    omega
end
end WienerOrientations
