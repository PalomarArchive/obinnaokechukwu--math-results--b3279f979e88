module

public import Shellsort.BoxPacking
public import Shellsort.FirstExpansion

@[expose] public section

/-! # The active gaps at one circumference (Proposition 5)
All quantities are computed from the actual ordered list, with multiplicities.
The separation hypothesis of product packing is proved from Lemma 4.
-/

open Finset
namespace Shellsort

/-- Exact inversion charge at an index of the list. -/
noncomputable def charge (n : ℕ) (H : List ℕ) (j : Fin H.length) : ℕ :=
  worst n (H.take j.val) (H.get j)

/-- The individual activation window, with both endpoints included. -/
noncomputable def active (n : ℕ) (H : List ℕ) (q : ℝ) : Finset (Fin H.length) := by
  classical
  exact Finset.univ.filter fun j => 2*(H.get j : ℝ) ≤ q ∧
      q ≤ (2+256*(charge n H j : ℝ)/n)*(H.get j : ℝ)

private theorem first_hit {q : ℝ} [Fact (0<q)] {n g : ℕ} (H : List ℕ)
    (hp : ∀ h ∈ H, 0 < h) (hg : g ∈ H) (hqn : q ≤ n)
    (a : AddCircle q) (hhit : (g:ℝ) ≤ ‖g • a‖) :
    ∃ j ∈ active n H q, (H.get j : ℝ) ≤ ‖H.get j • a‖ := by
  classical
  let hits := Finset.univ.filter fun j : Fin H.length => (H.get j : ℝ) ≤ ‖H.get j • a‖
  obtain ⟨idx, hi⟩ := List.mem_iff_get.1 hg
  have hne : hits.Nonempty := ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hhit⟩⟩
  let j := hits.min' hne
  have hh := (Finset.mem_filter.1 (hits.min'_mem hne)).2
  have hc (b : ℕ) (hb : b ∈ H.take j.val) : ‖b • a‖ < (b:ℝ) := by
    by_contra! hbad
    obtain ⟨i,h₀,h₁⟩ := List.mem_iff_getElem.1 hb
    rw [List.getElem_take] at h₁
    rw [List.length_take] at h₀
    let k : Fin H.length := ⟨i, lt_of_lt_of_le h₀ (min_le_right _ _)⟩
    have hki : H.get k = b := h₁
    have hk : k ∈ hits := Finset.mem_filter.2 ⟨Finset.mem_univ _, hki ▸ hbad⟩
    have Hle : j ≤ k := hits.min'_le _ hk
    exact (not_le_of_gt (show k < j from h₀.trans_le (min_le_left _ _))) Hle
  have hjp : 0 < H.get j := hp _ (List.get_mem H j)
  obtain ⟨hlo,hup⟩ := first_expanded_gap a (H.take j.val) hc hjp hqn hh
  have hjpr : 0 < (H.get j:ℝ) := by exact_mod_cast hjp
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_div_iff₀ hjpr).1 hlo,
    (div_le_iff₀ hjpr).1 hup⟩, hh⟩

private theorem scale_norm {q T : ℝ} {g : ℕ} (he : (g:ℝ)*T=q) (u : ℝ) :
    ‖g • (u : AddCircle q)‖ = (g:ℝ)*‖(u : AddCircle T)‖ := by
  subst q
  simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul, abs_of_nonneg (show (0:ℝ) ≤ (g:ℝ) from Nat.cast_nonneg g)] using
    (AddCircle.norm_coe_mul T u (g:ℝ))

/-- The product bound for every real scale. It suffices that g occurs in the list,
so this includes in particular the paper's minimum g. -/
theorem gap_packing {n g : ℕ} (H : List ℕ) (hp : ∀ h ∈ H, 0 < h) (hg : g ∈ H)
    (q : ℝ) (hlo : 2*(g:ℝ) ≤ q) (hqn : q ≤ n) :
    q/(g:ℝ) ≤ ∏ j ∈ active n H q, q/(H.get j:ℝ) := by
  classical
  have hgp : 0 < (g:ℝ) := by exact_mod_cast hp g hg
  let T := q/(g:ℝ)
  have hT2 : 2 ≤ T := (le_div_iff₀ hgp).2 hlo
  let _ : Fact (0<T) := ⟨by linarith⟩
  let _ : Fact (0<q) := ⟨by linarith⟩
  let J := active n H q
  let side (j : J) := (H.get j.val:ℝ)
  let rep (s : AddCircle T) : ℝ := (AddCircle.equivIco T 0 s).val
  let c (j : J) (s : AddCircle T) : AddCircle q := H.get j.val • ((rep s : ℝ) : AddCircle q)
  have hmrep : Measurable rep := measurable_subtype_coe.comp (AddCircle.measurableEquivIco T 0).measurable
  have hcm (j : J) : Measurable (c j) := ((continuous_id.nsmul (H.get j.val)).measurable.comp (AddCircle.measurable_mk'.comp hmrep))
  have hsp (j : J) : 0 < side j := by change 0 < (H.get j.val:ℝ); exact_mod_cast hp _ (List.get_mem H j.val)
  have hsq (j : J) : side j ≤ q := by
    have H' : 2*side j ≤ q := (Finset.mem_filter.1 j.property).2.1
    linarith [hsp j]
  have hs (s t : AddCircle T) (hd : 1 ≤ ‖s-t‖) :
      ∃ j : J, side j ≤ dist (c j s) (c j t) := by
    let v := rep s-rep t
    have sv : (v : AddCircle T) = s-t := by
      change (((rep s-rep t : ℝ)) : AddCircle T) = s-t
      rw [AddCircle.coe_sub, show ((rep s : ℝ) : AddCircle T) = s from AddCircle.coe_equivIco,
        show ((rep t : ℝ) : AddCircle T) = t from AddCircle.coe_equivIco]
    have eqT : (g:ℝ)*T=q := by dsimp [T]; field_simp
    have hex : (g:ℝ) ≤ ‖g • (v : AddCircle q)‖ := by
      rw [scale_norm eqT, sv]; simpa using mul_le_mul_of_nonneg_left hd hgp.le
    obtain ⟨j,hj,he⟩ := first_hit H hp hg hqn (v : AddCircle q) hex
    refine ⟨⟨j,hj⟩, ?_⟩
    change (H.get j : ℝ) ≤ dist (H.get j • _) (H.get j • _)
    rw [dist_eq_norm, ← nsmul_sub, ← AddCircle.coe_sub]
    exact he
  have HH := box_packing hT2 side hsp hsq c hcm hs
  exact HH.trans_eq (Finset.prod_coe_sort J (fun j => q/(H.get j:ℝ)))

end Shellsort
