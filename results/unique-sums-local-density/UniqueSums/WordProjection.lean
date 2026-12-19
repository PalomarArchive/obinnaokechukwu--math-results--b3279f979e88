module

public import UniqueSums.BudgetSufficiency

@[expose] public section

/-! # Projections and cylinder counts for raw binary words
A word fixed on a set F of digit positions has at most 2^(N−#F) completions.
Projection packs the bits owned by one stream into consecutive input ranks. -/
namespace UniqueSums
open scoped BigOperators Classical

abbrev ones := Finset.equivBitIndices
noncomputable abbrev ofOnes := Finset.equivBitIndices.symm

theorem bit_one_iff (v j : ℕ) : j∈ones v ↔ v.testBit j=true := by
  simp [ones,Finset.equivBitIndices_apply]
theorem ofOnes_bit (W : Finset ℕ) (j : ℕ) : (ofOnes W).testBit j=true ↔ j∈W := by
  rw [←bit_one_iff]; exact Iff.of_eq (congrArg (fun s : Finset ℕ => j∈s) (Finset.equivBitIndices.apply_symm_apply W))

def ownerOnes {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (v : ℕ) : Finset ℕ := (ones v).filter (o ·=i)
noncomputable def projectWord {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (v : ℕ) : ℕ :=
  ofOnes ((ownerOnes o i v).image (freeCount o i))
noncomputable def rawPiece {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (v : ℕ) : ℕ :=
  ofOnes (ownerOnes o i v)

theorem project_free {r : ℕ} (o : ℕ→Fin r) {i : Fin r} (v : ℕ) {j : ℕ} (hj : o j=i) :
    (projectWord o i v).testBit (freeCount o i j)=v.testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [projectWord,ofOnes_bit,←bit_one_iff]
  constructor
  · rintro h; obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
    obtain ⟨hb,ho⟩:=Finset.mem_filter.mp hp
    exact free_rank_eq o ho hj he ▸ hb
  · intro h; exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨h,hj⟩,rfl⟩

theorem raw_sum {r : ℕ} (o : ℕ→Fin r) (v : ℕ) : ∑ i, rawPiece o i v=v := by
  have H : ∑ i : Fin r, ∑ j ∈ (ones v).filter (o ·=i),2^j = ∑ j ∈ ones v,(2:ℕ)^j :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  exact H.trans (Finset.equivBitIndices.symm_apply_apply v)

theorem points_avoiding_fixed_bits (N : ℕ) (W F : Finset ℕ) (hF : F⊆Finset.range N)
    (hw : W⊆Finset.range (2^N)) (hfix : ∀ v∈W, ∀ w∈W, ∀ j∈F, v.testBit j=w.testBit j) :
    W.card≤2^(N-F.card) := by
  classical
  let R:=Finset.range N \ F
  have hR : R.card=N-F.card := by simp [R,Finset.card_sdiff_of_subset hF]
  rw [←hR,←Finset.card_powerset]
  let keep := fun v : ℕ => ones v \ F
  apply Finset.card_le_card_of_injOn keep
  · intro v hv; apply Finset.mem_powerset.mpr; intro j hj
    obtain ⟨H,H'⟩:=Finset.mem_sdiff.mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ?_, H'⟩
    by_contra! h
    have hz:=Nat.testBit_eq_false_of_lt ((Finset.mem_range.mp (hw hv)).trans_le (Nat.pow_le_pow_right (by decide) h))
    simp [hz] at H
  · intro v hv w hw' eq; apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j∈F
    · exact hfix _ hv _ hw' j hj
    · apply Bool.eq_iff_iff.mpr; rw [←bit_one_iff,←bit_one_iff]
      simpa [keep,hj] using Iff.of_eq (congrArg (fun s : Finset ℕ => j∈s) eq)

theorem prefix_cylinder {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (N d q : ℕ)
    (hd : d≤freeCount o i N) (W : Finset ℕ) (hw : W⊆Finset.range (2^N))
    (H : ∀ v∈W,projectWord o i v%2^d=q) : W.card≤2^(N-d) := by
  classical
  let F := (freeBelow o i N).filter (fun j => freeCount o i j<d)
  have hc : F.card=d := by
    have hi : Set.InjOn (freeCount o i) (F : Set ℕ) := by
      intro a ha b hb he; exact free_rank_eq o (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 he
    have he : F.image (freeCount o i)=Finset.range d := by
      ext k; constructor
      · intro hh; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hh; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro hh; have hk:=Finset.mem_range.mp hh
        obtain ⟨j,hj,ho,hq⟩:=rank_surject_below o i N k (hk.trans_le hd)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ho⟩,hq ▸ hk⟩,hq⟩
    simpa [Finset.card_image_of_injOn hi] using congrArg Finset.card he
  rw [←hc]
  apply points_avoiding_fixed_bits _ _ F ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) hw
  intro v hv w hw' j hj
  obtain ⟨hF,hk⟩:=Finset.mem_filter.mp hj
  have ho := (Finset.mem_filter.mp hF).2
  have eq := congrArg (fun z : ℕ => z.testBit (freeCount o i j)) ((H v hv).trans (H w hw').symm)
  simpa [Nat.testBit_mod_two_pow,hk,project_free o _ ho] using eq

end UniqueSums
