module

public import AdderBounds.Avoid

@[expose] public section

/-! # Simultaneous labelled forest counts by averaging a permutation -/

noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph.Config
variable {E V : Type} [Fintype E] [DecidableEq E]
def pairWeight (g h : E → Edge V) (p : ℝ) :=
   ∑ F ∈ forests g univ, ∑ G ∈ forests h univ with Disjoint F G, p ^ (F.card + G.card)
def hits (T : Finset (Finset E)) (π : Equiv.Perm E) :=
   ∑ F ∈ T, ∑ G ∈ T, if Disjoint F (G.image π) then (1:ℝ) else 0
theorem hit_bound {T : Finset (Finset E)} {k : ℕ} (hk : k ≤ Fintype.card E)
    (ht : ∀ F ∈ T, F.card ≤ k) :
    ∃ π : Equiv.Perm E, (T.card:ℝ)^2 * avoid (Fintype.card E) k ≤ hits T π := by
  have hp : 0 < (Fintype.card (Equiv.Perm E):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg (F G : Finset E) (hf : F ∈ T) (hg : G ∈ T) :=
    (le_div_iff₀ hp).mp (avoid_subsets (ht F hf) (ht G hg) hk)
  have hs := sum_le_sum (s:=T) fun F hf => sum_le_sum (s:=T) fun G hg => havg F G hf hg
  have hs' : (∑ _π : Equiv.Perm E, (T.card:ℝ)^2 * avoid (Fintype.card E) k) ≤
      ∑ π : Equiv.Perm E, hits T π := by
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs ⊢
    unfold hits
    rw [sum_comm]
    conv_rhs =>
      arg 2
      ext F
      rw [sum_comm]
    convert hs using 1
    ring
  obtain ⟨π,_,hπ⟩ := exists_le_of_sum_le univ_nonempty hs'
  exact ⟨π,hπ⟩

omit [Fintype E] in
theorem relabel {g : E → Edge V} {F : Finset E} (h : Acyclic g F) (π : Equiv.Perm E) :
    Acyclic (g ∘ π.symm) (F.image π) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hl : link (g ∘ π.symm) ((F.erase i).image π) = link g (F.erase i) := by
    funext x y
    simp [link]
  rw [← image_erase π.injective, hl, Function.comp_apply, π.symm_apply_apply]
  exact h i hi

lemma relabel_incident [DecidableEq V] (g : E → Edge V) (π : Equiv.Perm E) (v : V) :
    (incident (g ∘ π.symm) univ v).card = (incident g univ v).card := by
  have he : (incident g univ v).image π = incident (g ∘ π.symm) univ v := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    simp [incident,π.injective.eq_iff]
  rw [← he,card_image_of_injective _ π.injective]

private theorem hits_weight {T : Finset (Finset E)} {g : E → Edge V} {r : ℕ} {p : ℝ}
    (ht : ∀ F ∈ T, F.card = r ∧ Acyclic g F) (π : Equiv.Perm E) (hp : 0 ≤ p) :
    (p^r)^2 * hits T π ≤ pairWeight g (g ∘ π.symm) p := by
  have h₁ : T ⊆ forests g univ := fun F h =>
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(ht F h).2⟩
  have h₂ : T.image (Finset.image π) ⊆ forests (g ∘ π.symm) univ := by
    intro G h
    obtain ⟨F,hf,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),relabel (ht F hf).2 π⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h₁ (f:=fun F =>
    ∑ G ∈ forests (g ∘ π.symm) univ with Disjoint F G, p^(F.card + G.card))
    (fun _ _ _ => sum_nonneg fun _ _ => pow_nonneg hp _))
  rw [hits,mul_sum]
  apply sum_le_sum
  intro F hf
  rw [sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h₂ (f:=fun G =>
    if Disjoint F G then p^(F.card + G.card) else 0) (fun _ _ _ => by split <;> positivity))
  rw [sum_image (image_injective π.injective).injOn,mul_sum]
  apply sum_le_sum
  intro G hg
  rw [card_image_of_injective G π.injective,(ht F hf).1,(ht G hg).1,pow_add,sq]
  split <;> simp

theorem pair_high {L d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L)
    (hm : 4*K ≤ L*d) {p : ℝ} (hp : 0 ≤ p) :
    ∃ g h : Ends L d → Edge (Fin L ⊕ Fin L),
      (∀ v, (incident g univ v).card = d) ∧ (∀ v, (incident h univ v).card = d) ∧
      (p^(2*K-1)*Z L d K)^2 * avoid (L*d) (2*K) ≤ pairWeight g h p := by
  have havg : (∑ _π : Equiv.Perm (Ends L d), Z L d K) ≤
      ∑ π : Equiv.Perm (Ends L d), ((trees K π).card : ℝ) := by
    have hc : 0 < (Fintype.card (Equiv.Perm (Ends L d)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ hc).mp (expected_trees hd hK hL).symm.le
  obtain ⟨π,_,hπ⟩ := exists_le_of_sum_le univ_nonempty havg
  have ht (F) (hf : F ∈ trees K π) : F.card = 2*K-1 ∧ Acyclic (regular π) F :=
    ⟨(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hf).1).1).2,(mem_filter.mp hf).2.2⟩
  have he : Fintype.card (Ends L d) = L*d := by simp [Ends]
  obtain ⟨σ,hσ⟩ := hit_bound (T:=trees K π) (k:=2*K) (by rw [he]; omega)
    (fun F hf => (ht F hf).1.le.trans (Nat.sub_le _ _))
  rw [he] at hσ
  refine ⟨_,_,regular_degree π, fun v => (relabel_incident _ σ v).trans (regular_degree π v),?_⟩
  rw [mul_pow,mul_assoc]
  apply le_trans _ (hits_weight ht σ hp)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Z_pos hd hK hL).le hπ 2)
    (avoid_log (by omega : 2*(2*K) ≤ L*d)).1.le) hσ
end AdderBounds.Graph.Config
