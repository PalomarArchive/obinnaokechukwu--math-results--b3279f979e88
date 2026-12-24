module
public import Patience.ButsonMinorMomentHigh
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! Finite separated selection and the level-set cover in Drappeau–Shao
§6.1. Splitting the period into two half intervals avoids wrapping
choices in the argument for maximal separated subsets. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory
open scoped ENNReal
noncomputable section

private def spacedReal (N : ℕ) (T : Finset ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x∈T → y∈T → x≠y → 1/(N:ℝ) < |x-y|

private theorem spacedReal_card_le {N : ℕ} (hN : 0<N) {a : ℝ} {T : Finset ℝ}
    (hT : (T : Set ℝ) ⊆ Icc a (a+1)) (hsep : spacedReal N T) : T.card≤N+1 := by
  let g (x : ℝ) := ⌊(x-a)*(N:ℝ)⌋₊
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hnonneg (x : ℝ) (hx : x∈T) : 0≤(x-a)*(N:ℝ) :=
    mul_nonneg (sub_nonneg.mpr (hT hx).1) hN'.le
  have hbound (x : ℝ) (hx : x∈T) : g x ∈ Finset.range (N+1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    exact mul_le_of_le_one_left hN'.le (by linarith [(hT hx).2])
  have hinj : Set.InjOn g T := by
    intro x hx y hy h
    by_contra! hne
    have hx₁ : (g x:ℝ)≤(x-a)*(N:ℝ) := Nat.floor_le (hnonneg x hx)
    have hy₁ : (g y:ℝ)≤(y-a)*(N:ℝ) := Nat.floor_le (hnonneg y hy)
    have hx₂ : (x-a)*(N:ℝ)<(g x:ℝ)+1 := Nat.lt_floor_add_one _
    have hy₂ : (y-a)*(N:ℝ)<(g y:ℝ)+1 := Nat.lt_floor_add_one _
    rw [h] at hx₁ hx₂
    have habs : |x-y|<1/(N:ℝ) := by
      apply abs_lt.mpr
      constructor
      · rw [← neg_div]
        apply (div_lt_iff₀ hN').mpr
        nlinarith only [hx₁,hy₂]
      · apply (lt_div_iff₀ hN').mpr
        nlinarith only [hy₁,hx₂]
    exact (lt_asymm habs (hsep hx hy hne))
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn g hbound hinj

private theorem exists_spacedReal_cover {N : ℕ} (hN : 0<N) {a : ℝ} {A : Set ℝ}
    (hA : A⊆Icc a (a+1)) :
    ∃ T : Finset ℝ, (T : Set ℝ)⊆A ∧ spacedReal N T ∧
      ∀ x∈A, ∃ z∈T, |x-z|≤1/(N:ℝ) := by
  classical
  let P (n : ℕ) := ∃ T : Finset ℝ, T.card=n ∧ (T : Set ℝ)⊆A ∧ spacedReal N T
  have hzero : P 0 := ⟨∅, by simp, by simp, by simp [spacedReal]⟩
  obtain ⟨T,hT,ht,hsep⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le (N+1)) hzero
  refine ⟨T,ht,hsep,?_⟩
  intro x hx
  by_contra! hnot
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hxnot : x∉T := by
    intro he
    have hh := hnot x he
    simp only [sub_self,abs_zero] at hh
    exact (not_lt_of_ge (div_nonneg (by norm_num : (0:ℝ)≤1) hN'.le)) hh
  have hnew : (↑(insert x T) : Set ℝ)⊆A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · exact ht hz
  have hsp : spacedReal N (insert x T) := by
    intro v w hv hw hne
    rcases Finset.mem_insert.mp hv with hvx|hvT
    · subst v
      rcases Finset.mem_insert.mp hw with hwx|hwT
      · exact (hne hwx.symm).elim
      · exact hnot w hwT
    · rcases Finset.mem_insert.mp hw with hwx|hwT
      · subst w
        rw [abs_sub_comm]
        exact hnot v hvT
      · exact hsep hvT hwT hne
  have hcap := spacedReal_card_le hN (hnew.trans hA) hsp
  have hmax := Nat.le_findGreatest (P:=P) hcap ⟨insert x T,rfl,hnew,hsp⟩
  rw [Finset.card_insert_of_notMem hxnot,hT] at hmax
  omega

private theorem cover_volume_le {N : ℕ} (hN : 0<N) {A : Set ℝ} {T : Finset ℝ}
    (hcover : ∀ x∈A, ∃ z∈T, |x-z|≤1/(N:ℝ)) :
    (volume : Measure ℝ).real A ≤ (2/(N:ℝ))*T.card := by
  let I (z : ℝ) := Icc (z-1/(N:ℝ)) (z+1/(N:ℝ))
  have hsub : A ⊆ ⋃ z∈T, I z := by
    intro x hx
    obtain ⟨z,hz,hd⟩ := hcover x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,⟨by linarith,by linarith⟩⟩⟩
  have hμ : (volume : Measure ℝ) (⋃ z∈T, I z) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_biUnion_finset_le T I) ?_).ne
    exact ENNReal.sum_lt_top.mpr (fun z _ => measure_Icc_lt_top)
  refine (measureReal_mono hsub hμ).trans ((measureReal_biUnion_finset_le T I).trans_eq ?_)
  have hI (z : ℝ) : (volume : Measure ℝ).real (I z)=2/(N:ℝ) := by
    have hN' : (0:ℝ)<N := by exact_mod_cast hN
    change (volume : Measure ℝ).real (Icc (z-1/(N:ℝ)) (z+1/(N:ℝ))) = _
    rw [Measure.real_def, Real.volume_Icc,
      show z+1/(N:ℝ)-(z-1/(N:ℝ))=2/(N:ℝ) by ring,
      ENNReal.toReal_ofReal (div_nonneg (by norm_num) hN'.le)]
  simp [hI,nsmul_eq_mul,mul_comm]

private theorem card_to_measure_half {N : ℕ} (hN : 0<N)
    {A H : Set ℝ} (hAH : A⊆H) {a : ℝ} (hA : A⊆Icc a (a+1/2)) {M : ℝ}
    (hcard : ∀ T : Finset ℝ, (T : Set ℝ)⊆H →
      (∀ ⦃x y : ℝ⦄, x∈T → y∈T → x≠y → (1:ℝ)/N ≤ ‖((x-y:ℝ):AddCircle (1:ℝ))‖) →
      (T.card:ℝ)≤M) : (volume : Measure ℝ).real A ≤ (2/(N:ℝ))*M := by
  obtain ⟨T,hT,hsep,hcover⟩ := exists_spacedReal_cover hN
    (hA.trans (Icc_subset_Icc_right (by linarith : a+1/2≤a+1)))
  apply (cover_volume_le hN hcover).trans
  refine mul_le_mul_of_nonneg_left (hcard T (hT.trans hAH) ?_) (by positivity)
  intro x y hx hy hne
  have habs : |x-y|≤|(1:ℝ)|/2 := by
    rw [abs_one]
    have hx' := hA (hT hx)
    have hy' := hA (hT hy)
    exact abs_le.mpr ⟨by linarith [hx'.1,hy'.2],by linarith [hx'.2,hy'.1]⟩
  rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num : (1:ℝ)≠0)).2 habs]
  exact (hsep hx hy hne).le

/-- The source maximal separated-set step for the actual high-value set.
Any bound M for genuine circularly separated choices yields a measure
bound 4M/N. The factor 4 accounts for the two half-period covers. -/
theorem smoothMomentHigh_measure_of_spaced_card {N : ℕ} (hN : 0<N) {y γ M : ℝ}
    (hcard : ∀ T : Finset ℝ, (T : Set ℝ)⊆smoothMomentHigh N y γ →
      (∀ ⦃x z : ℝ⦄, x∈T → z∈T → x≠z → (1:ℝ)/N ≤ ‖((x-z:ℝ):AddCircle (1:ℝ))‖) →
      (T.card:ℝ)≤M) :
    (volume : Measure ℝ).real (smoothMomentHigh N y γ) ≤ 4*M/N := by
  let H := smoothMomentHigh N y γ
  let A := H ∩ Icc 0 (1/2)
  let B := H ∩ Icc (1/2) 1
  have hcover : H=A∪B := by
    apply Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
    intro x hx
    have h₀ : 0≤x := hx.1.1
    have h₁ : x≤1 := hx.1.2.le
    exact (le_total x (1/2)).elim
      (fun h => Or.inl ⟨hx,h₀,h⟩) (fun h => Or.inr ⟨hx,h,h₁⟩)
  have hA := card_to_measure_half hN (A:=A) (H:=H) (a:=0) inter_subset_left
    (by simpa only [zero_add] using
      (inter_subset_right : A ⊆ Icc (0:ℝ) (1/2))) hcard
  have hB := card_to_measure_half hN (A:=B) (H:=H) (a:=(1:ℝ)/2) inter_subset_left
    (by simpa only [show (1:ℝ)/2+1/2=1 by norm_num] using
      (inter_subset_right : B ⊆ Icc (1/2:ℝ) 1)) hcard
  change (volume : Measure ℝ).real H ≤ _
  rw [hcover]
  calc
    _ ≤ (volume : Measure ℝ).real A + (volume : Measure ℝ).real B := measureReal_union_le _ _
    _ ≤ (2/(N:ℝ))*M+(2/(N:ℝ))*M := add_le_add hA hB
    _ = _ := by ring

end
end Patience.Sharp
