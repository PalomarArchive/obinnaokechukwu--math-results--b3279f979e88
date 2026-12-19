module

public import AdderBounds.MarkedSets
public import AdderBounds.GraphCodes

@[expose] public section

/-! # Trees in the bipartite configuration model (Lemma 11)
Both shores consist of L labelled vertices with d labelled ends each.
A tree is a set of 2K−1 left labels having K occupied vertices on each
shore, with no cycle. We also verify connectivity on its occupied vertices.
-/
noncomputable section
open Finset Relation
open scoped Classical
namespace AdderBounds.Graph.Config

abbrev Ends (L d : ℕ) := Fin L × Fin d
variable {L d K : ℕ}
abbrev regular (π : Equiv.Perm (Ends L d)) := graph Prod.fst Prod.fst π
def trees (K : ℕ) (π : Equiv.Perm (Ends L d)) :=
  (selected L d K (2*K-1)).filter fun S =>
    S.image π ∈ selected L d K (2*K-1) ∧ Acyclic (regular π) S
def Z (L d K : ℕ) : ℝ :=
    (L.choose K : ℝ)^2 * ((K-1).factorial : ℝ)^2 * (d:ℝ)^(2*K) *
    (((d-1)*K).choose (K-1) : ℝ)^2 * (L*d-(2*K-1)).factorial / (L*d).factorial

private lemma connected {E V : Type} [DecidableEq V] [DecidableEq E]
    {g : E → Edge V} {S : Finset E} (h : Acyclic g S) (W : Finset V)
    (hs : S.card+1 = W.card) (hw : ∀ i ∈ S, (g i).tail ∈ W ∧ (g i).head ∈ W)
    (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) : EqvGen (link g S) x y := by
  by_contra he
  let P := EqvGen (link g S) x
  have heq (i) (hi : i ∈ S) : P (g i).tail ↔ P (g i).head := by
    have hl : EqvGen (link g S) (g i).tail (g i).head := .rel _ _ ⟨i,hi,rfl,rfl⟩
    exact ⟨fun hv => .trans _ _ _ hv hl,fun hv => .trans _ _ _ hv (.symm _ _ hl)⟩
  have hb (R : V → Prop) [DecidablePred R] (hn : (W.filter R).Nonempty)
      (hr : ∀ i ∈ S, R (g i).tail ↔ R (g i).head) :
      (S.filter fun i => R (g i).tail).card < (W.filter R).card := by
    have ha : Acyclic g (S.filter fun i => R (g i).tail) := by
      intro i hi hh
      apply h i (mem_filter.mp hi).1
      have hm : link g ((S.filter fun j => R (g j).tail).erase i) ≤ link g (S.erase i) := by
        rintro _ _ ⟨j,hj,rfl,rfl⟩
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact ⟨j,mem_erase.mpr ⟨hne,(mem_filter.mp hj).1⟩,rfl,rfl⟩
      exact EqvGen.mono hm _ _ hh
    apply ha.size _ hn
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact ⟨mem_filter.mpr ⟨(hw i hi).1,hv⟩,mem_filter.mpr ⟨(hw i hi).2,(hr i hi).mp hv⟩⟩
  have h₁ := hb P ⟨x,mem_filter.mpr ⟨hx,.refl _⟩⟩ heq
  have h₂ := hb (fun w => ¬ P w) ⟨y,mem_filter.mpr ⟨hy,he⟩⟩ (fun i hi => not_congr (heq i hi))
  have := card_filter_add_card_filter_not (s:=S) (fun i => P (g i).tail)
  have := card_filter_add_card_filter_not (s:=W) P
  omega

private lemma profile {r : ℕ} {S : Finset (Ends L d)} (h : S ∈ selected L d K r) :
    S.card = r ∧ (S.image Prod.fst).card = K := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨(mem_powersetCard.mp h₁).2,h₂⟩

private lemma perm_card (π : Equiv.Perm (Ends L d)) (S : Finset (Ends L d)) :
    (if S.image π ∈ selected L d K (2*K-1) ∧ Acyclic (regular π) S then 1 else 0) =
      ∑ T ∈ selected L d K (2*K-1), if Fits Prod.fst Prod.fst S T π then 1 else 0 := by
  unfold Fits
  simp_rw [cuts_iff]
  by_cases h : Acyclic (regular π) S
  · simp only [regular] at h
    simp [regular, h]
  · simp only [regular] at h
    simp [regular, h]

private lemma tree_total :
    (∑ π : Equiv.Perm (Ends L d), (trees K π).card) =
      ∑ S ∈ selected L d K (2*K-1), ∑ T ∈ selected L d K (2*K-1),
        (matchesOn Prod.fst Prod.fst S T).card := by
  simp only [trees, matchesOn, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [perm_card]
  exact sum_comm

private lemma marked_weight (hK : 2 ≤ K) :
    (∑ S ∈ selected L d K (2*K-1), weight Prod.fst S) =
    (K-1).factorial * (L.choose K * (d^K * ((d-1)*K).choose (K-1))) := by
  have he : ∀ S ∈ selected L d K (2*K-1), weight Prod.fst S =
      (K-1).factorial * marks Prod.fst S := fun _ hs => by rw [weight,(profile hs).2]
  rw [sum_congr rfl he, ← mul_sum, selected_marks (by omega), show 2*K-1-K = K-1 by omega]

private lemma paired_total (hK : 2 ≤ K) :
    (∑ π : Equiv.Perm (Ends L d), (trees K π).card) =
    (L*d-(2*K-1)).factorial *
      ((K-1).factorial * (L.choose K * (d^K * ((d-1)*K).choose (K-1))))^2 := by
  let U := selected L d K (2*K-1)
  have count (S) (hs : S ∈ U) (T) (ht : T ∈ U) :
      (matchesOn Prod.fst Prod.fst S T).card =
      (L*d-(2*K-1)).factorial * weight Prod.fst S * weight Prod.fst T := by
    obtain ⟨h₁,h₂⟩ := profile hs
    obtain ⟨h₃,h₄⟩ := profile ht
    rw [matches_count _ _ _ _ (by omega) (by omega) (by omega), h₁,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [tree_total, ← marked_weight (L:=L) (d:=d) hK, sq, ← mul_assoc, mul_sum _ _ (L*d-(2*K-1)).factorial, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  exact sum_congr rfl (count S hS)

theorem tree_connected (π : Equiv.Perm (Ends L d)) {S : Finset (Ends L d)} (h : S ∈ trees K π)
    (hK : 2 ≤ K) :
    let W := (S.image Prod.fst).disjSum ((S.image π).image Prod.fst)
    ∀ x ∈ W, ∀ y ∈ W, Relation.EqvGen (link (regular π) S) x y := by
  obtain ⟨hl,hr,ha⟩ := mem_filter.mp h
  obtain ⟨hs,h₁⟩ := profile hl
  have h₂ := (profile hr).2
  apply connected ha
  · rw [card_disjSum, h₁,h₂,hs]; omega
  · intro i hi
    exact ⟨inl_mem_disjSum.mpr (mem_image_of_mem _ hi),
      inr_mem_disjSum.mpr (mem_image_of_mem _ (mem_image_of_mem π hi))⟩

theorem expected_trees (_hd : 2 ≤ d) (hK : 2 ≤ K) (_hL : K ≤ L) :
    (∑ π : Equiv.Perm (Ends L d), ((trees K π).card : ℝ)) /
      (Fintype.card (Equiv.Perm (Ends L d)) : ℝ) = Z L d K := by
  rw [← Nat.cast_sum, paired_total hK, Fintype.card_perm, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Z]
  push_cast
  rw [pow_mul' (d:ℝ)]
  ring

theorem regular_degree (π : Equiv.Perm (Ends L d)) (v : Fin L ⊕ Fin L) :
    (incident (regular π) univ v).card = d := by
  cases v with
  | inl u =>
    have h : incident (regular π) univ (.inl u) =
        (univ : Finset (Fin d)).image (fun j => (u,j)) := by
      ext ⟨w,j⟩
      by_cases he : w = u <;> simp [incident, regular, graph, column, unitAt, he, Ne.symm, eq_comm]
    rw [h, card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), card_univ,
      Fintype.card_fin]
  | inr u =>
    have h : (incident (regular π) univ (.inr u)).image π =
        (univ : Finset (Fin d)).image (fun j => (u,j)) := by
      ext ⟨w,j⟩
      constructor
      · intro hm
        obtain ⟨e,he,he'⟩ := mem_image.mp hm
        have hw : w = u := by
          by_contra hne
          simp [incident, regular, graph, column, unitAt, he', Ne.symm hne] at he
        subst w
        exact mem_image_of_mem _ (mem_univ j)
      · intro hm
        obtain ⟨k,_,hk⟩ := mem_image.mp hm
        rw [← hk]
        refine mem_image.mpr ⟨π.symm (u,k), ?_, π.apply_symm_apply _⟩
        simp [incident, regular, graph, column, unitAt]
    rw [← card_image_of_injective _ π.injective, h,
      card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), card_univ, Fintype.card_fin]

theorem exists_regular (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) {p : ℝ} (hp : 0 ≤ p) :
    ∃ π : Equiv.Perm (Ends L d), p^(2*K-1) * Z L d K ≤ growth (regular π) p := by
  have havg : (∑ _π : Equiv.Perm (Ends L d), Z L d K) ≤
      ∑ π : Equiv.Perm (Ends L d), ((trees K π).card : ℝ) := by
    have hc : 0 < (Fintype.card (Equiv.Perm (Ends L d)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ hc).mp (expected_trees hd hK hL).symm.le
  obtain ⟨π,_,hπ⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨π,(mul_le_mul_of_nonneg_left hπ (pow_nonneg hp _)).trans ?_⟩
  have hs : trees K π ⊆ forests (regular π) univ := fun S h =>
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(mem_filter.mp h).2.2⟩
  have he (S) (h : S ∈ trees K π) : p^S.card = p^(2*K-1) := by
    rw [(profile (mem_filter.mp h).1).1]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun S => p^S.card)
    (fun _ _ _ => pow_nonneg hp _))
  rw [sum_congr rfl he, sum_const,nsmul_eq_mul,mul_comm]

end AdderBounds.Graph.Config
