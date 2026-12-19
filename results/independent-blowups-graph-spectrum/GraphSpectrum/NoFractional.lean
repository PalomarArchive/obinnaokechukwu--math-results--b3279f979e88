module

public import GraphSpectrum.Basic
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# The pentagon pair cannot witness failure of fractional monotonicity

Section 9. We keep both levels of tags in the target. If some outer letter
is missing, the two remaining edges and both tags define a cover by cliques.
Applying the half-unit packing argument in doubled units amounts to counting
at most two preimages per class.
-/
namespace GraphSpectrum

namespace PentagonObstruction

private abbrev C := Graph.cycle 5
private abbrev Src (m e : ℕ) := (Fin m × Fin 5) × Fin e
private abbrev Dst (m e : ℕ) := (Fin 5 × Fin m) × Fin e
private abbrev Adj := (SimpleGraph.cycleGraph 5).Adj

private theorem diameter : ∀ i j : Fin 5, Adj i j ∨ ∃ k, Adj i k ∧ Adj k j := by
  decide

private theorem triangle_free : ∀ i j k : Fin 5, Adj i j → Adj i k → ¬ Adj j k := by
  decide

/-- After deleting a, group the next two letters and the last two. -/
private def edge (a i : Fin 5) : Fin 2 := if (i - a).val ≤ 2 then 0 else 1

private theorem edge_cover : ∀ a i j : Fin 5, i ≠ a → j ≠ a →
    edge a i = edge a j → Adj i j ∨ i = j := by
  decide

variable {m e : ℕ}

private theorem target_conf {x y : Dst m e} (h : Adj x.1.1 y.1.1) :
    ((C.blowup m).blowup e).conf x y := by
  apply (Graph.conf_blowup (G := C.blowup m) x y).2
  left
  have h' := (Graph.conf_blowup (G := C) x.1 y.1).2 (Or.inl h)
  exact h'.resolve_left (fun he => h.ne (congrArg Prod.fst he))

private theorem source_conf {x y : Src m e} (h : ((C.copies m).blowup e).conf x y) :
    x.1.1 = y.1.1 ∧ (x = y ∨ Adj x.1.2 y.1.2) := by
  rcases (Graph.conf_blowup (G := C.copies m) x y).1 h with h | rfl
  · have h' := (Graph.conf_copies (G := C) x.1 y.1).1 (Or.inr h)
    exact ⟨h'.1, Or.inr (h'.2.resolve_left (fun he => h.ne (Prod.ext h'.1 he)))⟩
  · exact ⟨rfl, Or.inl rfl⟩

private theorem all_letters (hm : 1 < m) (he : 0 < e) (g : Src m e → Fin 5)
    (hg : Function.Surjective g)
    (step : ∀ x y, Adj (g x) (g y) → x.1.1 = y.1.1) : False := by
  have same (x y : Src m e) : x.1.1 = y.1.1 := by
    rcases diameter (g x) (g y) with h | ⟨k, hx, hy⟩
    · exact step x y h
    · obtain ⟨z, rfl⟩ := hg k
      exact (step x z hx).trans (step z y hy)
  have h := same ((⟨0, by omega⟩, 0), ⟨0, he⟩) ((⟨1, hm⟩, 0), ⟨0, he⟩)
  exact Nat.zero_ne_one (congrArg Fin.val h)

private theorem missing_letter (hm : 1 < m) (he : 0 < e)
    (f : Src m e → Dst m e)
    (hf : ∀ x y, ((C.blowup m).blowup e).conf (f x) (f y) →
      ((C.copies m).blowup e).conf x y)
    (a : Fin 5) (ha : ∀ x, (f x).1.1 ≠ a) : False := by
  let color (x : Src m e) : Fin 2 × Fin m × Fin e :=
    (edge a (f x).1.1, (f x).1.2, (f x).2)
  have adj (x y : Src m e) (hc : color x = color y) (hne : x ≠ y) :
      Adj x.1.2 y.1.2 := by
    apply Or.resolve_left _ hne
    apply (source_conf (x := x) (y := y) _).2
    apply hf
    rcases edge_cover a _ _ (ha x) (ha y) (congrArg Prod.fst hc) with h | h
    · exact target_conf h
    · exact Or.inl (Prod.ext (Prod.ext h (congrArg (fun c => c.2.1) hc))
        (congrArg (fun c => c.2.2) hc))
  have hcard : Fintype.card (Fin 2 × Fin m × Fin e) * 2 < Fintype.card (Src m e) := by
    simp only [Src, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_pos (show 0 < m by omega) he]
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color hcard
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  exact triangle_free _ _ _ (adj x y (hx.trans hy.symm) hxy)
    (adj x z (hx.trans hz.symm) hxz) (adj y z (hy.trans hz.symm) hyz)

end PentagonObstruction

open PentagonObstruction in
/-- No common positive blow-up gives this comparison, for any m > 1. -/
theorem pentagon_no_fractional {m e : ℕ} (hm : 1 < m) (he : 0 < e) :
    ¬ ((((Graph.cycle 5).copies m).blowup e) ≼ (((Graph.cycle 5).blowup m).blowup e)) := by
  rintro ⟨f,hf⟩
  let g (x : Src m e) := (f x).1.1
  by_cases hs : Function.Surjective g
  · exact all_letters hm he g hs fun x y h => (source_conf (hf x y (target_conf h))).1
  · obtain ⟨a,ha⟩ := not_forall.mp hs
    exact missing_letter hm he f hf a (not_exists.mp ha)

end GraphSpectrum
