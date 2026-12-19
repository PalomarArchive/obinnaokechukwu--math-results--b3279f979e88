module

public import GraphSpectrum.Comparison

@[expose] public section

/-!
# Codes and copy labels

The equivalence between an independent family and a comparison from an
edgeless graph (§2), and the exact scaling of its optimum under disjoint
copies (§3). No disjointness of images is assumed outside a code.
-/

noncomputable section
open Finset
namespace GraphSpectrum
namespace Graph

variable {G H : Graph}

theorem card_le_alpha_of_code {A : Type} [Fintype A] (f : A → G.V)
    (h : ∀ x y, G.conf (f x) (f y) → x = y) : Fintype.card A ≤ G.alpha := by
  classical
  have hi : Function.Injective f := fun x y hxy => h x y (.inl hxy)
  have hs : G.graph.IsIndepSet (univ.image f : Finset G.V) := by
    intro x hx y hy ne hadj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ne (congrArg f (h _ _ (.inr hadj)))
  simpa only [alpha, card_image_of_injective _ hi, card_univ] using hs.card_le_indepNum

theorem edgeless_alpha_le (G : Graph) : edgeless G.alpha ≼ G := by
  obtain ⟨s,hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G.graph)
  let e : Fin G.alpha ≃ s := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe s).trans hs.card_eq)).symm
  refine ⟨fun i => e i, fun x y h => Or.inl (e.injective (Subtype.ext ?_))⟩
  exact h.elim id fun a => by
    by_contra ne
    exact hs.isIndepSet (e x).property (e y).property ne a

theorem edgeless_le_iff_alpha {m : ℕ} : edgeless m ≼ G ↔ m ≤ G.alpha := by
  constructor
  · rintro ⟨f,hf⟩
    have h := card_le_alpha_of_code (G := G) (A := Fin m) f
      (fun x y h => (conf_edgeless x y).mp (hf x y h))
    simpa only [Fintype.card_fin] using h
  · exact fun h => (edgeless_le_iff.mpr h).trans G.edgeless_alpha_le

theorem alpha_mono (h : G ≼ H) : G.alpha ≤ H.alpha :=
  edgeless_le_iff_alpha.mp (G.edgeless_alpha_le.trans h)

theorem Equivalent.alpha_eq (h : G.Equivalent H) : G.alpha = H.alpha :=
  le_antisymm (alpha_mono h.1) (alpha_mono h.2)

theorem alpha_edgeless (m : ℕ) : (edgeless m).alpha = m :=
  le_antisymm (edgeless_le_iff.mp (edgeless m).edgeless_alpha_le)
    (edgeless_le_iff_alpha.mp (.refl _))

theorem alpha_le_card (G : Graph) : G.alpha ≤ G.card :=
  edgeless_le_iff.mp (G.edgeless_alpha_le.trans G.le_edgeless)

theorem one_le_alpha (hG : Nonempty G.V) : 1 ≤ G.alpha :=
  edgeless_le_iff_alpha.mp (one_le hG)

theorem alpha_copies (G : Graph) (m : ℕ) : (G.copies m).alpha = m * G.alpha := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := (G.copies m).graph)
    let tag : (G.copies m).V → Fin m := fun x => x.1
    have split : s.card = ∑ i : Fin m, (s.filter fun x => tag x = i).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have part (i : Fin m) : (s.filter fun x => tag x = i).card ≤ G.alpha := by
      let a := s.filter fun x => tag x = i
      rw [← Fintype.card_coe a]
      apply card_le_alpha_of_code (G := G) (fun x : a => x.val.2)
      intro x y h
      obtain ⟨hx,hxi⟩ := mem_filter.mp x.property
      obtain ⟨hy,hyi⟩ := mem_filter.mp y.property
      apply Subtype.ext
      have hc := (conf_copies (G := G) (m := m) x.val y.val).mpr ⟨hxi.trans hyi.symm,h⟩
      exact hc.elim id fun hadj => by
        by_contra hne
        exact hs.isIndepSet hx hy hne hadj
    calc
      (G.copies m).alpha = s.card := hs.card_eq.symm
      _ = _ := split
      _ ≤ ∑ _ : Fin m, G.alpha := sum_le_sum (fun i _ => part i)
      _ = m * G.alpha := by simp
  · exact edgeless_le_iff_alpha.mp ((edgeless_mul m G.alpha).1.trans
      (G.edgeless_alpha_le.copies_mono m))

theorem alpha_strong_ge (G H : Graph) : G.alpha * H.alpha ≤ (G.strong H).alpha :=
  edgeless_le_iff_alpha.mp ((edgeless_mul G.alpha H.alpha).1.trans
    (G.edgeless_alpha_le.strong_mono H.edgeless_alpha_le))

@[simp] theorem card_power (G : Graph) (n : ℕ) : (G.power n).card = G.card ^ n := by
  change Fintype.card (Fin n → G.V) = Fintype.card G.V ^ n
  rw [Fintype.card_fun, Fintype.card_fin]

theorem power_nonempty (hG : Nonempty G.V) (n : ℕ) : Nonempty (G.power n).V :=
  hG.elim fun x => ⟨fun _ => x⟩

end Graph

namespace IsSpectral
variable {f : Graph → ℝ} (hf : IsSpectral f)
include hf

theorem power (G : Graph) (n : ℕ) : f (G.power n) = f G ^ n := by
  induction n with
  | zero => rw [hf.congr G.power_zero, hf.unit, pow_zero]
  | succ n ih => rw [hf.congr (G.power_succ n), hf.mul, ih, pow_succ']

theorem alpha_le (G : Graph) : (G.alpha : ℝ) ≤ f G :=
  (hf.edgeless _).symm.trans_le (hf.mono G.edgeless_alpha_le)

end IsSpectral
end GraphSpectrum
