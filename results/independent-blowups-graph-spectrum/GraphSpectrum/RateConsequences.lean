module

public import GraphSpectrum.Conventions
public import GraphSpectrum.Witnesses
public import GraphSpectrum.Rate

@[expose] public section

/-!
# Fixed witnesses at growing tag sizes (§7)

For the ordinary pairs of tagged graphs, one strict witness suffices
for a positive rate lower bound in the limit. These are not the pairs
with extra tags on both sides in Proposition 7.2.
-/

open Filter Topology
namespace GraphSpectrum

theorem side_bits_rounding (X Y : Graph) (n : ℕ) :
    let b := Real.logb 2 (sideCount X Y n)
    b ≤ (⌈b⌉ : ℤ) ∧ (⌈b⌉ : ℤ) < b + 1 := by
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

theorem pentagon_rate :
    Tendsto (fun m => rate ((Graph.cycle 5).copies m) ((Graph.cycle 5).blowup m))
      atTop (𝓝 (Real.logb 2 (Real.sqrt 5 / 2))) := by
  have h := (blowup_rate (G := Graph.cycle 5) ⟨(0 : Fin 5)⟩).1
  rwa [pentagon_packing, pentagon_capacity, pentagon_quotient] at h

private theorem split_tags (G : Graph) (m n : ℕ) :
    G.blowup (m+n) ≼ (G.blowup m).add (G.blowup n) := by
  apply (Graph.compare_iff_compl_hom _ _).2
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let T := (G.blowup m).add (G.blowup n)
  let a : G.V × Fin (m+n) → T.V := fun p =>
    Equiv.prodSumDistrib G.V (Fin m) (Fin n) (p.1, e.symm p.2)
  refine ⟨⟨a, ?_⟩⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  have hc := (Conventions.complete_inner G (m+n) (x,e i) (y,e j)).mp h
  cases i <;> cases j <;> simp only [a, Equiv.symm_apply_apply,
    Equiv.prodSumDistrib_apply_left, Equiv.prodSumDistrib_apply_right]
  · refine (Conventions.join_left _ _ _ _).mpr ((Conventions.complete_inner G m _ _).mpr ?_)
    exact hc.imp_right (fun a => ⟨a.1,fun w => a.2 (congrArg (e ∘ Sum.inl) w)⟩)
  · exact Conventions.join_cross _ _ _ _
  · exact (Conventions.join_cross _ _ _ _).symm
  · refine (Conventions.join_right _ _ _ _).mpr ((Conventions.complete_inner G n _ _).mpr ?_)
    exact hc.imp_right (fun a => ⟨a.1,fun w => a.2 (congrArg (e ∘ Sum.inr) w)⟩)

theorem normalized_tags {G : Graph} {f : Graph → ℝ} (hf : IsSpectral f) :
    ∃ C : ℝ, G.capacity ≤ C ∧
      IsGLB ((fun n : ℕ => f (G.blowup n) / n) '' Set.Ici 1) C ∧
      Tendsto (fun n : ℕ => f (G.blowup n) / n) atTop (𝓝 C) := by
  have sub : Subadditive (fun n => f (G.blowup n)) :=
    fun m n => (hf.mono (split_tags G m n)).trans_eq (hf.add _ _)
  have hb : BddBelow (Set.range fun n : ℕ => f (G.blowup n) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (hf.nonneg _) (Nat.cast_nonneg _)
  have hlim := sub.tendsto_lim hb
  refine ⟨sub.lim, ge_of_tendsto hlim ?_, ?_, hlim⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    simpa only [Graph.blowup,hf.edgeless] using (spectral_sandwich hf G (Graph.edgeless n)).1
  · rw [Subadditive.lim]
    exact isGLB_csInf ((Set.nonempty_Ici).image _) (hb.mono (Set.image_subset_range _ _))

theorem strict_rate_lower {G : Graph} (hG : Nonempty G.V) {f : Graph → ℝ}
    (hf : IsSpectral f) {k : ℕ} (hk : 0 < k) (hs : f (G.blowup k) < k * f G) :
    ∃ L : ℝ, 1 < k * f G / f (G.blowup k) ∧ k * f G / f (G.blowup k) ≤ L ∧
      Tendsto (fun m : ℕ => m * f G / f (G.blowup m)) atTop (𝓝 L) ∧
      0 < Real.logb 2 L ∧
      Tendsto (fun m : ℕ => Real.logb 2 (max 1 (m * f G / f (G.blowup m))))
        atTop (𝓝 (Real.logb 2 L)) ∧
      ∀ m : ℕ, 0 < m → Real.logb 2 (max 1 (m * f G / f (G.blowup m))) ≤
        rate (G.copies m) (G.blowup m) := by
  obtain ⟨C,hC,hl,hlim⟩ := normalized_tags (G := G) hf
  have hp := (Graph.capacity_pos hG).trans_le hC
  have hB (m : ℕ) (hm : 0 < m) : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  have h₁ := (one_lt_div (hf.pos (hB k hk))).2 hs
  have h₂ : k * f G / f (G.blowup k) ≤ f G / C := by
    rw [mul_comm (k : ℝ), ← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (hf.nonneg G) hp (hl.1 ⟨k,hk,rfl⟩)
  have h₃ := h₁.trans_le h₂
  have ht : Tendsto (fun m : ℕ => m * f G / f (G.blowup m)) atTop (𝓝 (f G / C)) := by
    apply ((tendsto_const_nhds (x := f G)).div hlim hp.ne').congr'
    filter_upwards with m
    change f G / (f (G.blowup m) / m) = _
    rw [div_div_eq_mul_div, mul_comm]
  refine ⟨_,h₁,h₂,ht,Real.logb_pos one_lt_two h₃,?_,?_⟩
  · have h := (tendsto_const_nhds (x := (1:ℝ))).max ht
    rw [max_eq_right h₃.le] at h
    exact h.logb (b := 2) (zero_lt_one.trans h₃).ne'
  · intro m hm
    have hX : Nonempty (G.copies m).V := ⟨(⟨0,hm⟩,hG.some)⟩
    rw [(simulation_rate hX (hB m hm)).2.2]
    apply Real.logb_le_logb_of_le one_lt_two (lt_max_of_lt_left zero_lt_one)
    apply max_le_max le_rfl
    rw [← hf.copies]
    exact (rho_isGreatest hX (hB m hm)).2 ⟨f,hf,rfl⟩

end GraphSpectrum
