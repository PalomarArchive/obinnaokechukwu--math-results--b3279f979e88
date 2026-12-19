module

public import Mathlib.Algebra.BigOperators.Field
public import GraphSpectrum.Packing.Optimum

@[expose] public section

/-! # Product laws for fractional packing

§2 and §9. On the lower side we use the sharper lexicographic-clique test;
on the upper side, strong-product clique rectangles suffice.
-/

noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum
variable {G H : Graph} {w : G.V → ℝ} {v : H.V → ℝ}

/-- Project the clique, then test the actual (possibly varying) fibre over each letter. -/
theorem Graph.Feasible.lex (hw : G.Feasible w) (hv : H.Feasible v) :
    (G.lex H).Feasible (fun p => w p.1 * v p.2) := by
  refine ⟨fun _ => mul_nonneg (hw.nonneg _) (hv.nonneg _), ?_⟩
  intro A hA
  change Finset (G.V × H.V) at A
  have hconf (a b : G.V × H.V) (ha : a ∈ A) (hb : b ∈ A) :
      G.graph.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.conf a.2 b.2) := by
    apply (Graph.conf_lex (G := G) (H := H) a b).mp
    by_cases he : a = b
    · exact .inl he
    · exact .inr (hA ha hb he)
  have hC : G.graph.IsClique (A.image Prod.fst) := by
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact (hconf a b ha hb).resolve_right (fun h => hne h.1)
  have hmap (p : G.V × H.V) (hp : p ∈ A) : p.1 ∈ A.image Prod.fst :=
    mem_image_of_mem _ hp
  apply le_trans _ (hw.clique _ hC)
  erw [← sum_fiberwise_of_maps_to (g := Prod.fst) hmap
    (fun p : G.V × H.V => w p.1 * v p.2)]
  refine sum_le_sum fun x _ => ?_
  let B := A.filter (fun p => p.1 = x)
  have heq {a b : G.V × H.V} (ha : a ∈ B) (hb : b ∈ B) : a.1 = b.1 :=
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hinj : Set.InjOn Prod.snd (↑B : Set (G.V × H.V)) :=
    fun _ ha _ hb e => Prod.ext (heq ha hb) e
  have hB : H.graph.IsClique (B.image Prod.snd) := by
    intro u hu z hz hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    have h := hconf a b (mem_filter.mp ha).1 (mem_filter.mp hb).1
    exact (h.resolve_left (fun h' => h'.ne (heq ha hb))).2.resolve_left hne
  have hsum := hv.clique _ hB
  rw [sum_image hinj] at hsum
  calc
    _ = w x * ∑ p ∈ B, v p.2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ w x := mul_le_of_le_one_right (hw.nonneg x) hsum

theorem packing_lex_lower (G H : Graph) :
    G.kappa * H.kappa ≤ (G.lex H).kappa := by
  obtain ⟨w, hw, ew⟩ := G.optimal
  obtain ⟨v, hv, ev⟩ := H.optimal
  rw [← ew, ← ev]
  apply le_trans _ (hw.lex hv).mass_le
  change (∑ x, w x) * (∑ y, v y) ≤ ∑ z : G.V × H.V, w z.1 * v z.2
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  exact le_rfl

/-- Test the strong-product packing on every rectangle A × B. -/
theorem Graph.Feasible.clique_marginal {b : (G.strong H).V → ℝ}
    (hb : (G.strong H).Feasible b) (A : Finset G.V) (hA : G.graph.IsClique A) :
    H.Feasible (fun y => ∑ x ∈ A, b (x,y)) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => hb.nonneg _, ?_⟩
  intro B hB
  have hrect : (G.strong H).graph.IsClique (↑(A ×ˢ B) : Set (G.V × H.V)) := by
    intro u hu z hz ne
    have hu' := mem_product.mp hu
    have hz' := mem_product.mp hz
    refine Or.resolve_left ((Graph.conf_strong (G := G) (H := H) u z).mpr ⟨?_, ?_⟩) ne
    · by_cases h : u.1 = z.1
      · exact .inl h
      · exact .inr (hA hu'.1 hz'.1 h)
    · by_cases h : u.2 = z.2
      · exact .inl h
      · exact .inr (hB hu'.2 hz'.2 h)
  rw [sum_comm, ← sum_product A B (fun z : G.V × H.V => b z)]
  exact hb.clique _ hrect

theorem packing_strong_upper (G H : Graph) :
    (G.strong H).kappa ≤ G.kappa * H.kappa := by
  obtain ⟨b, hb, eb⟩ := (G.strong H).optimal
  have htotal : (G.strong H).kappa = ∑ x : G.V, ∑ y : H.V, b (x, y) :=
    eb.symm.trans (Fintype.sum_prod_type (fun p : G.V × H.V => b p))
  rw [htotal]
  by_cases hH : Nonempty H.V
  · have hpos : 0 < H.kappa := packing_state.pos hH
    let w : G.V → ℝ := fun x => (∑ y, b (x,y)) / H.kappa
    have hw : G.Feasible w := by
      refine ⟨fun _ => div_nonneg (sum_nonneg fun _ _ => hb.nonneg _) hpos.le, ?_⟩
      intro A hA
      unfold w
      rw [← sum_div, div_le_iff₀ hpos, one_mul, sum_comm]
      exact (hb.clique_marginal A hA).mass_le
    rw [← div_le_iff₀ hpos, sum_div]
    exact hw.mass_le
  · have : IsEmpty H.V := not_nonempty_iff.mp hH
    have hz (x : G.V) : (∑ y : H.V, b (x,y)) = 0 := sum_of_isEmpty _
    simp only [hz, sum_const_zero]
    exact mul_nonneg (packing_state.nonneg _) (packing_state.nonneg _)

theorem packing_mul (G H : Graph) : (G.strong H).kappa = G.kappa * H.kappa :=
  le_antisymm (packing_strong_upper G H)
    ((packing_lex_lower G H).trans (packing_mono (G.lex_le_strong H)))

theorem packing_spectral : IsSpectral Graph.kappa := ⟨packing_state, packing_mul⟩

theorem packing_lex (G H : Graph) : (G.lex H).kappa = G.kappa * H.kappa :=
  le_antisymm ((packing_mono (G.lex_le_strong H)).trans (packing_strong_upper G H))
    (packing_lex_lower G H)

theorem packing_blowup (G : Graph) (m : ℕ) : (G.blowup m).kappa = m * G.kappa := by
  unfold Graph.blowup
  rw [packing_lex, packing_state.edgeless, mul_comm]

end GraphSpectrum
