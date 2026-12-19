module

public import Mathlib.Data.Finset.Powerset
public import GraphSpectrum.Basic
public import GraphSpectrum.TagCloud
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# The two mass bounds, image shells and interpolation

Section 4, equations (two-masses) through (shell). Products are taken over
actual letters; only the graph comparison, not injectivity, is assumed.
-/

open Finset
open scoped Classical
noncomputable section

namespace GraphSpectrum
namespace Graph
variable {G : Graph} {w : G.V → ℝ}

/-- Feasibility of the coordinatewise product of a packing. -/
theorem Feasible.power (hw : G.Feasible w) (n : ℕ) :
    (G.power n).Feasible (fun x => ∏ i, w (x i)) := by
  refine ⟨fun x => prod_nonneg (fun i _ => hw.nonneg (x i)), ?_⟩
  intro A hA
  let C (i : Fin n) := A.image (fun x => x i)
  have hC (i : Fin n) : G.graph.IsClique (C i) := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hxy : x ≠ y := fun he => hne (congrArg (fun z => z i) he)
    exact ((conf_power x y).mp (.inr (hA hx hy hxy)) i).resolve_left hne
  let f (i : Fin n) (a : G.V) := if a ∈ C i then w a else 0
  have hf (i : Fin n) (a : G.V) : 0 ≤ f i a := by
    unfold f
    split
    · exact hw.nonneg _
    · exact le_rfl
  calc
    (∑ x ∈ A, ∏ i, w (x i)) = ∑ x ∈ A, ∏ i, f i (x i) := by
      refine sum_congr rfl fun x hx => prod_congr rfl fun i _ => ?_
      exact (ite_eq_left (show x i ∈ C i from mem_image_of_mem _ hx)).symm
    _ ≤ ∑ x : Fin n → G.V, ∏ i, f i (x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun x _ _ => prod_nonneg fun i _ => hf i (x i))
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ ≤ 1 := by
      refine prod_le_one₀ (fun i _ => sum_nonneg fun a _ => hf i a) fun i _ => ?_
      simp only [f, ← sum_filter]
      simpa using hw.clique _ (hC i)

theorem Feasible.copies (hw : G.Feasible w) (s : ℕ) :
    (G.copies s).Feasible (fun x => w x.2) := by
  refine ⟨fun x => hw.nonneg _, ?_⟩
  intro A hA
  have pair (x y : Fin s × G.V) (hx : x ∈ A) (hy : y ∈ A) :
      x.1 = y.1 ∧ G.conf x.2 y.2 := by
    apply (conf_copies x y).mp
    by_cases hxy : x = y
    · exact .inl hxy
    · exact .inr (hA hx hy hxy)
  have hinj : Set.InjOn (fun x : (G.copies s).V => x.2) (A : Set (G.copies s).V) :=
    fun x hx y hy h => Prod.ext (pair x y hx hy).1 h
  rw [← sum_image (f := w) hinj]
  apply hw.clique
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact (pair x y hx hy).2.resolve_left hab

end Graph

namespace Sampling
variable {F G H : Graph} {s t n m : ℕ} {w : F.V → ℝ}

def weight (F : Graph) (s n : ℕ) (w : F.V → ℝ)
    (x : ((F.power n).copies s).V) : ℝ := ∏ i, w (x.2 i)

theorem total_weight (F : Graph) (s n : ℕ) (w : F.V → ℝ) :
    (∑ x, weight F s n w x) = (s : ℝ) * F.mass w ^ n := by
  change (∑ x : Fin s × (Fin n → F.V), ∏ i, w (x.2 i)) = _
  rw [Fintype.sum_prod_type]
  have h : (∑ x : Fin n → F.V, ∏ i, w (x i)) = F.mass w ^ n := by
    rw [← Fintype.prod_sum (fun _ : Fin n => w)]
    simp [Graph.mass]
  simp [h]

theorem closed_product (F : Graph) (s n : ℕ) (x : Fin s × (Fin n → F.V))
    (f : Fin n → F.V → ℝ) :
    ∑ y ∈ ((F.power n).copies s).closed x, ∏ i, f i (y.2 i) =
      ∏ i, ∑ z ∈ F.closed (x.2 i), f i z := by
  simp only [Graph.closed, sum_filter]
  change (∑ y : Fin s × (Fin n → F.V), if ((F.power n).copies s).conf x y
    then ∏ i, f i (y.2 i) else 0) = _
  have conf (y : Fin s × (Fin n → F.V)) :
      ((F.power n).copies s).conf x y ↔ x.1 = y.1 ∧ ∀ i, F.conf (x.2 i) (y.2 i) :=
    (Graph.conf_copies (G := F.power n) (m := s) x y).trans
      (and_congr_right (fun _ => Graph.conf_power x.2 y.2))
  rw [Fintype.sum_prod_type, sum_eq_single x.1]
  · rw [Fintype.prod_sum (fun i z => if F.conf (x.2 i) z then f i z else 0)]
    refine sum_congr rfl fun y _ => ?_
    simp only [conf, true_and]
    by_cases h : ∀ i, F.conf (x.2 i) (y i)
    · simp [h]
    have h' := h
    push Not at h'
    obtain ⟨i, hi⟩ := h'
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  · intro a _ ha
    simp [conf, Ne.symm ha]
  · simp

theorem closed_weight (hw : F.Feasible w) (x : ((F.power n).copies s).V) :
    ∑ y ∈ ((F.power n).copies s).closed x, weight F s n w y ≤
      F.localMass w ^ n := by
  unfold weight
  erw [closed_product F s n x (fun _ => w)]
  calc
    _ ≤ ∏ _i : Fin n, F.localMass w := by
      refine prod_le_prod₀ (fun i _ => sum_nonneg fun z _ => hw.nonneg z) ?_
      intro i _
      exact le_csSup (Set.finite_range _).bddAbove ⟨x.2 i, rfl⟩
    _ = _ := by simp

def rivals (F H : Graph) (φ : F.V → H.V) (x : F.V) : Finset F.V :=
  univ.filter (fun y => H.conf (φ x) (φ y))

theorem fiber_le_one (hw : F.Feasible w) (φ : F.V → H.V)
    (hφ : ∀ x y, H.conf (φ x) (φ y) → F.conf x y) (z : H.V) :
    (∑ y with φ y = z, w y) ≤ 1 := by
  apply hw.clique
  intro a ha b hb hab
  have e := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact (hφ a b (.inl e)).resolve_left hab

theorem fiber_bound (hw : F.Feasible w) (φ : F.V → H.V)
    (hφ : ∀ x y, H.conf (φ x) (φ y) → F.conf x y) (x : F.V)
    (f : H.V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ rivals F H φ x, w y * f (φ y) ≤ ∑ z ∈ H.closed (φ x), f z := by
  have hmap (y : F.V) (hy : y ∈ rivals F H φ x) : φ y ∈ H.closed (φ x) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun z _ => ?_
  calc
    _ = (∑ y ∈ rivals F H φ x with φ y = z, w y) * f z := by
      rw [sum_mul]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ ≤ 1 * f z := by
      refine mul_le_mul_of_nonneg_right ?_ (hf z)
      exact (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ _)) (fun i _ _ => hw.nonneg i)).trans
        (fiber_le_one (H := H) hw φ hφ z)
    _ = _ := one_mul _

/-- A single coordinate: one unchanged pair, and all tags over each strict
neighbor. The closed neighborhood includes the unchanged letter. -/
private theorem one_shell (G : Graph) (x : G.V × Fin m) (q : ℝ) :
    ∑ y ∈ (G.blowup m).closed x, (if x.1 ≠ y.1 then q else 1) =
      1 + (((G.closed x.1).card - 1 : ℕ) : ℝ) * m * q := by
  unfold Graph.closed
  rw [sum_filter]
  change (∑ y : G.V × Fin m, if (G.blowup m).conf x y then
      (if x.1 ≠ y.1 then q else 1) else 0) = _
  have decomp (y : G.V × Fin m) :
      (if (G.blowup m).conf x y then (if x.1 ≠ y.1 then q else 1) else 0) =
      (if x = y then (1 : ℝ) else 0) + (if G.graph.Adj x.1 y.1 then q else 0) := by
    by_cases e : x = y
    · subst y
      simp
    by_cases a : G.graph.Adj x.1 y.1
    · have hxy := (Graph.conf_blowup (G := G) x y).mpr (.inl a)
      simp [e, a, a.ne, hxy]
    have hxy : ¬(G.blowup m).conf x y :=
      mt (Graph.conf_blowup x y).mp (not_or.mpr ⟨a, e⟩)
    simp [hxy, e, a]
  simp_rw [decomp]
  rw [sum_add_distrib, Fintype.sum_ite_eq x (fun _ => (1 : ℝ)), Fintype.sum_prod_type]
  have hadj : (univ.filter (G.graph.Adj x.1)) = (G.closed x.1).erase x.1 := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_erase, Graph.closed, Graph.conf]
    exact ⟨fun h => ⟨h.ne.symm, .inr h⟩, fun h => h.2.resolve_left h.1.symm⟩
  have hmem : x.1 ∈ G.closed x.1 := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
  change (1 + ∑ y : G.V, ∑ _a : Fin m, if G.graph.Adj x.1 y then q else 0) =
    1 + (((G.closed x.1).card - 1 : ℕ) : ℝ) * m * q
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter (G.graph.Adj x.1) (fun _ => (m : ℝ) * q), hadj, sum_const,
    card_erase_of_mem hmem, nsmul_eq_mul, mul_assoc]

/-- Factor all image shells simultaneously rather than summing estimates for
the individual radii. This identity is valid for every real indeterminate. -/
theorem shell_product (G : Graph) (x : Word G.V m n t) (q : ℝ) :
    (∑ y ∈ (((G.blowup m).power n).copies t).closed x, q ^ changes x y) =
      ∏ i, (1 + (((G.closed (x.2 i).1).card - 1 : ℕ) : ℝ) * m * q) := by
  let f := fun (i : Fin n) (a : (G.blowup m).V) =>
    if (x.2 i).1 ≠ a.1 then q else 1
  have he (y : Word G.V m n t) : q ^ changes x y = ∏ i, f i (y.2 i) := by
    unfold f changes
    rw [← prod_filter (fun i => (x.2 i).1 ≠ (y.2 i).1) (fun _ => q), prod_const]
  refine Eq.trans ?_ ((closed_product (G.blowup m) t n x f).trans ?_)
  · exact sum_congr rfl fun y _ => he y
  · exact prod_congr rfl fun i _ => one_shell G (x.2 i) q

private theorem rpow_pow (u : ℝ) (hu : 0 ≤ u) (a : ℝ) (n : ℕ) :
    (u ^ n) ^ a = (u ^ a) ^ n := by
  rw [← Real.rpow_natCast_mul hu, mul_comm, Real.rpow_mul_natCast hu]

/-- The full image side of (shell), before weighting its fibres. -/
theorem shell (G : Graph) (x : Word G.V m n t) (p : ℝ) (hm : 0 < m) :
    (∑ y ∈ (((G.blowup m).power n).copies t).closed x,
      ((m : ℝ)⁻¹ ^ changes x y) ^ p) ≤ (1 + (G.degreeMax : ℝ) * (m : ℝ) ^ (1-p)) ^ n := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : (m : ℝ) * ((m : ℝ)⁻¹ ^ p) = (m : ℝ) ^ (1 - p) := by
    rw [Real.rpow_sub hm', Real.rpow_one, Real.inv_rpow hm'.le, div_eq_mul_inv]
  simp_rw [rpow_pow _ (inv_nonneg.mpr hm'.le) p]
  rw [shell_product]
  calc
    _ ≤ ∏ _i : Fin n, (1 + (G.degreeMax : ℝ) * (m : ℝ) ^ (1-p)) := by
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [mul_assoc, hq]
      have hd : (G.closed (x.2 i).1).card - 1 ≤ G.degreeMax :=
        le_csSup (Set.finite_range _).bddAbove ⟨(x.2 i).1, rfl⟩
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
    _ = _ := by simp

theorem interpolate (F G : Graph) (w : F.V → ℝ) (hw : F.Feasible w)
    (hF : Nonempty F.V) (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    (φ : ((F.power n).copies s).V → Word G.V m n t)
    (hφ : ∀ x y, (((G.blowup m).power n).copies t).conf (φ x) (φ y) →
      ((F.power n).copies s).conf x y)
    (x : ((F.power n).copies s).V) :
    ∑ y ∈ rivals ((F.power n).copies s) (((G.blowup m).power n).copies t) φ x,
      weight F s n w y * (m : ℝ)⁻¹ ^ changes (φ x) (φ y) ≤
      loss (F.localMass w) G.degreeMax m p ^ n := by
  let X := (F.power n).copies s
  let Y := ((G.blowup m).power n).copies t
  let μ := weight F s n w
  let f := fun z : Word G.V m n t => (m : ℝ)⁻¹ ^ changes (φ x) z
  let A := rivals X Y φ x
  have hμ : X.Feasible μ := (hw.power n).copies s
  have hm0 : ∀ z, 0 ≤ f z := fun z => by unfold f; positivity
  have hD : 0 ≤ F.localMass w := by
    obtain ⟨a⟩ := hF
    exact (sum_nonneg (s:= F.closed a) (f:=w) (fun z _ => hw.nonneg z)).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩)
  have h1 : ∑ y ∈ A, μ y ≤ F.localMass w ^ n := by
    have sub : A ⊆ X.closed x := fun y hy =>
      mem_filter.mpr ⟨mem_univ _, hφ x y (mem_filter.mp hy).2⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => hμ.nonneg y)).trans
      (closed_weight (F:=F) (s:=s) (n:=n) hw x)
  have h2 : ∑ y ∈ A, μ y * f (φ y) ^ p ≤ (1 + (G.degreeMax : ℝ) * (m : ℝ) ^ (1-p)) ^ n := by
    apply (fiber_bound (F := X) (H := Y) (w := μ) hμ φ hφ x (fun z => f z ^ p) (fun z => Real.rpow_nonneg (hm0 z) p)).trans
    exact shell (n:=n) (m:=m) (t:=t) G (φ x) p hm
  change (∑ y ∈ A, μ y * f (φ y)) ≤ _
  apply (Real.inner_le_weight_mul_Lp_of_nonneg A hp.le μ (fun y => f (φ y))
    hμ.nonneg (fun y => hm0 (φ y))).trans
  have ha : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have hb : 0 ≤ p⁻¹ := inv_nonneg.mpr (zero_le_one.trans hp.le)
  have hmass := Real.rpow_le_rpow (sum_nonneg fun y _ => hμ.nonneg y) h1 ha
  have hsum := Real.rpow_le_rpow (sum_nonneg fun y _ =>
    mul_nonneg (hμ.nonneg y) (Real.rpow_nonneg (hm0 (φ y)) p)) h2 hb
  apply (mul_le_mul hmass hsum (Real.rpow_nonneg (sum_nonneg fun y _ =>
    mul_nonneg (hμ.nonneg y) (Real.rpow_nonneg (hm0 (φ y)) p)) _) (by positivity)).trans_eq
  rw [loss, mul_pow, one_div, rpow_pow _ hD, rpow_pow _ (by positivity)]

/-! ## Individual shells

The interpolation used the simultaneous product identity. Here is also
the intermediate per-radius estimate and its binomial sum from §4. -/

def changeSet {V : Type} (x y : Word V m n t) : Finset (Fin n) :=
  univ.filter fun i => (x.2 i).1 ≠ (y.2 i).1

private theorem marked_letter (G : Graph) (x : G.V × Fin m) (P : Prop) [Decidable P] :
    (∑ a ∈ (G.blowup m).closed x, (if (P ↔ x.1 ≠ a.1) then (1 : ℝ) else 0)) ≤
      (if P then (G.degreeMax : ℝ) * m else 1) := by
  have h0 := one_shell G x 0
  have h1 := one_shell G x 1
  by_cases h : P
  · rw [ite_eq_left h]
    have hd : (G.closed x.1).card - 1 ≤ G.degreeMax :=
      le_csSup (Set.finite_range _).bddAbove ⟨x.1, rfl⟩
    calc
      _ = (∑ a ∈ (G.blowup m).closed x, (if x.1 ≠ a.1 then (1 : ℝ) else 1)) -
          (∑ a ∈ (G.blowup m).closed x, (if x.1 ≠ a.1 then (0 : ℝ) else 1)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : x.1 = a.1 <;> simp [h, ha]
      _ = (((G.closed x.1).card - 1 : ℕ) : ℝ) * m := by rw [h1, h0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  · rw [ite_eq_right h]
    apply le_of_eq
    refine Eq.trans ?_ (h0.trans ?_)
    · refine sum_congr rfl fun a _ => ?_
      by_cases ha : x.1 = a.1 <;> simp [h, ha]
    · ring

theorem fixed_changes (G : Graph) (x : Word G.V m n t) (S : Finset (Fin n)) :
    (∑ y ∈ (((G.blowup m).power n).copies t).closed x with changeSet x y = S, (1 : ℝ)) ≤
      ((G.degreeMax : ℝ) * m) ^ S.card := by
  let f (i : Fin n) (a : (G.blowup m).V) :=
    if (i ∈ S ↔ (x.2 i).1 ≠ a.1) then (1 : ℝ) else 0
  have he (y : Word G.V m n t) : (if changeSet x y = S then (1 : ℝ) else 0) =
      ∏ i, f i (y.2 i) := by
    have iff : changeSet x y = S ↔ ∀ i, (i ∈ S ↔ (x.2 i).1 ≠ (y.2 i).1) := by
      simp only [Finset.ext_iff, changeSet, mem_filter, mem_univ, true_and]
      exact forall_congr' fun _ => iff_comm
    unfold f
    rw [Fintype.prod_boole]
    by_cases h : changeSet x y = S
    · rw [ite_eq_left h, ite_eq_left (iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h)]
  erw [sum_filter]
  apply le_of_eq_of_le (Eq.trans (sum_congr rfl fun y _ => he y)
    (closed_product (G.blowup m) t n x f))
  calc
    _ ≤ ∏ i, (if i ∈ S then (G.degreeMax : ℝ) * m else 1) := by
      apply prod_le_prod₀
      · intro i _
        refine sum_nonneg fun a _ => ?_
        unfold f
        split <;> simp
      · exact fun i _ => marked_letter G (x.2 i) (i ∈ S)
    _ = _ := by
      rw [← prod_filter (fun i => i ∈ S) (fun _ => (G.degreeMax : ℝ) * m)]
      simp

theorem shell_card (G : Graph) (x : Word G.V m n t) (j : ℕ) :
    (((((G.blowup m).power n).copies t).closed x).filter
      (fun y => changes x y = j)).card ≤ n.choose j * (G.degreeMax * m) ^ j := by
  let B := (((G.blowup m).power n).copies t).closed x
  let A := B.filter (fun y => changes x y = j)
  let C := powersetCard j (univ : Finset (Fin n))
  have maps (y) (hy : y ∈ A) : changeSet x y ∈ C :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hy).2⟩
  have bound : (A.card : ℝ) ≤ (n.choose j : ℝ) * ((G.degreeMax : ℝ) * m) ^ j := by
    calc
      _ = ∑ _y ∈ A, (1 : ℝ) := by simp
      _ = ∑ S ∈ C, ∑ y ∈ A with changeSet x y = S, (1 : ℝ) :=
        (sum_fiberwise_of_maps_to maps (fun _ => (1 : ℝ))).symm
      _ ≤ ∑ _S ∈ C, ((G.degreeMax : ℝ) * m) ^ j := by
        refine sum_le_sum fun S hS => ?_
        apply (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (show A ⊆ B from
          filter_subset _ _)) (fun _ _ _ => zero_le_one)).trans
        rw [← (mem_powersetCard.mp hS).2]
        exact fixed_changes G x S
      _ = _ := by simp [C, card_powersetCard]
  exact_mod_cast bound

theorem shell_binomial (d m n : ℕ) (p : ℝ) (hm : 0 < m) :
    (∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((d : ℝ) * m) ^ j *
      ((m : ℝ)⁻¹ ^ j) ^ p) = (1 + (d : ℝ) * (m : ℝ) ^ (1-p)) ^ n := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : (m : ℝ) * ((m : ℝ)⁻¹ ^ p) = (m : ℝ) ^ (1 - p) := by
    rw [Real.rpow_sub hm', Real.rpow_one, Real.inv_rpow hm'.le, div_eq_mul_inv]
  rw [add_comm (1 : ℝ), add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, rpow_pow _ (inv_nonneg.mpr hm'.le), mul_assoc,
    ← mul_pow, mul_assoc, hq, mul_comm]

end Sampling
end GraphSpectrum
