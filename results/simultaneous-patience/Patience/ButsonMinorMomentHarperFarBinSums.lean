module
public import Patience.ButsonMinorMomentHarperFarBins
public import Patience.ButsonMinorMomentHarperLocalWeight
public import Patience.ButsonMinorPointProgression

/-! Finite balanced residue sums in Harper equation (4.3),
including the three exceptional residues. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem harperBmod_of_nat_emod (j K : ℕ) :
    ((j%K:ℕ):ℤ).bmod K=(j:ℤ).bmod K := by
  simpa only [Int.natCast_emod] using Int.emod_bmod (j:ℤ) K

private theorem harperBmod_abs_eq_min (r : ℕ) {K : ℕ} (hr : r<K) :
    |((r:ℤ).bmod K:ℝ)|=((min r (K-r):ℕ):ℝ) := by
  have hmod : (r:ℤ)%(K:ℤ)=r := by exact_mod_cast Nat.mod_eq_of_lt hr
  rw [Int.bmod_eq_emod,hmod]
  by_cases h : (r:ℤ)≥((K:ℤ)+1)/2
  · rw [ite_eq_left h]
    have hrK : (r:ℝ)≤K := by exact_mod_cast hr.le
    have hn : K-r≤r := by omega
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_of_nonpos (by linarith),
      min_eq_right hn]
    push_cast [hr.le]
    ring
  · rw [ite_eq_right h]
    have hn : r≤K-r := by omega
    rw [Int.natCast_zero,Int.sub_zero,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r),min_eq_left hn]

private theorem harperFarBin_fiber_card {K J r : ℕ} (hK : 0<K) :
    (((Icc 1 J).filter (fun j => j%K=r)).card:ℝ)≤(J:ℝ)/K+1 := by
  apply minorProgression_card_le_real _ hK (a:=r) (B:=0) (Z:=(J:ℝ)) (by positivity)
  · intro j hj
    exact ⟨by positivity,by
      simpa only [zero_add] using (show (j:ℝ)≤J by exact_mod_cast (mem_Icc.mp (mem_filter.mp hj).1).2)⟩
  · intro j hj
    have hr := (mem_filter.mp hj).2
    rw [←hr]
    exact (Nat.mod_modEq j K).symm

/-- All nonexceptional balanced residues have the true harmonic
bound, with the uniform number of cells in a residue class. -/
theorem harperFarBin_centered_harmonic {K J : ℕ} (hK : 0<K) :
    (∑ j∈Icc 1 J,
      if (2:ℝ)≤|((j:ℤ).bmod K:ℝ)| then 1/|((j:ℤ).bmod K:ℝ)| else 0) ≤
      ((J:ℝ)/K+1)*(2*(1+log (K:ℝ))) := by
  classical
  let F (r : ℕ) := if (2:ℝ)≤|((r:ℤ).bmod K:ℝ)| then 1/|((r:ℤ).bmod K:ℝ)| else 0
  have hf (r : ℕ) : 0≤F r := by dsimp [F]; split_ifs <;> positivity
  have hK0 : (0:ℝ)<K := by exact_mod_cast hK
  have hK1 : (1:ℝ)≤K := by exact_mod_cast hK
  have he (j : ℕ) :
      (if (2:ℝ)≤|((j:ℤ).bmod K:ℝ)| then 1/|((j:ℤ).bmod K:ℝ)| else 0)=F (j%K) := by
    simp only [F,harperBmod_of_nat_emod]
  simp_rw [he]
  rw [←Finset.sum_fiberwise_of_maps_to
    (fun j (_ : j∈Icc 1 J) => mem_range.mpr (Nat.mod_lt j hK)) (fun j => F (j%K))]
  have hF (r : ℕ) :
      (∑ j∈Icc 1 J with j%K=r,F (j%K)) =
        (((Icc 1 J).filter (fun j => j%K=r)).card:ℝ)*F r := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ hj => congrArg F (mem_filter.mp hj).2)
  simp_rw [hF]
  refine (sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right
    (harperFarBin_fiber_card hK) (hf r))).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hrange : range K = insert 0 (Ico 1 K) := by
    ext r
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  rw [hrange,sum_insert (by simp)]
  have hF0 : F 0=0 := by
    simp [F]
  rw [hF0,zero_add]
  have hh := minorCenteredResidue_harmonic K hK
  calc
    _ ≤ ∑ r∈Ico 1 K, ((K:ℝ)/(min r (K-r):ℕ))/(K:ℝ) := by
      apply sum_le_sum
      intro r hr
      dsimp [F]
      rw [harperBmod_abs_eq_min r (mem_Ico.mp hr).2]
      split_ifs
      · field_simp; exact le_rfl
      · positivity
    _ = (∑ r∈Ico 1 K, (K:ℝ)/(min r (K-r):ℕ))/(K:ℝ) := by rw [sum_div]
    _ ≤ (2*(K:ℝ)*(1+log (K:ℝ)))/(K:ℝ) := div_le_div_of_nonneg_right hh hK0.le
    _ = _ := by field_simp

/-- A single actual exceptional residual class contributes only
O((1+log(J+1))/K), because no retained cell is below K/4. -/
theorem harperFarBin_one_exceptional_harmonic {K J r : ℕ} (hK : 0<K) :
    (∑ j∈(Icc 1 J).filter (fun j => j%K=r ∧ (K:ℝ)/4≤j),1/(j:ℝ))
      ≤ (4/(K:ℝ))*(1+log ((J:ℝ)+1)) := by
  classical
  let U := (Icc 1 J).filter (fun j => j%K=r ∧ (K:ℝ)/4≤j)
  let V := U.image (fun j => j/K)
  have hK0 : (0:ℝ)<K := by exact_mod_cast hK
  have hinj : Set.InjOn (fun j : ℕ => j/K) (U : Set ℕ) := by
    intro a ha b hb h
    have ha' : a%K=r := (mem_filter.mp ha).2.1
    have hb' : b%K=r := (mem_filter.mp hb).2.1
    have h1 := Nat.mod_add_div a K
    have h2 := Nat.mod_add_div b K
    change a/K=b/K at h
    rw [ha',h] at h1
    rw [hb'] at h2
    exact h1.symm.trans h2
  have hb (j : ℕ) (hj : j∈U) :
      1/(j:ℝ)≤(4/(K:ℝ))*(1/(((j/K:ℕ):ℝ)+1)) := by
    obtain ⟨hj,hmod,hjK⟩ := mem_filter.mp hj
    have hj0 : (0:ℝ)<j := by exact_mod_cast (mem_Icc.mp hj).1
    have hd : (K:ℝ)*((j/K:ℕ):ℝ)≤j := by
      have ht : K*(j/K)≤j := by have := Nat.mod_add_div j K; omega
      exact_mod_cast ht
    have hK' : (K:ℝ)*(((j/K:ℕ):ℝ)+1)≤4*(j:ℝ) := by
      by_cases h : j/K=0
      · simpa only [h,Nat.cast_zero,zero_add,mul_one] using (show (K:ℝ)≤4*(j:ℝ) by linarith)
      · have h1 : (1:ℝ)≤(j/K:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
        nlinarith only [hd,mul_le_mul_of_nonneg_left h1 hK0.le]
    have hKposit : 0<(K:ℝ)*(((j/K:ℕ):ℝ)+1) := by positivity
    rw [mul_one_div,div_div]
    exact (div_le_div_iff₀ hj0 hKposit).2 (by simpa only [one_mul] using hK')
  have he : (∑ j∈U,(4/(K:ℝ))*(1/(((j/K:ℕ):ℝ)+1))) =
      ∑ n∈V,(4/(K:ℝ))*(1/((n:ℝ)+1)) := by
    let f (n : ℕ) : ℝ := (4/(K:ℝ))*(1/((n:ℝ)+1))
    change (∑ j∈U,f (j/K)) = ∑ n∈V,f n
    exact (Finset.sum_image (f:=f) hinj).symm
  refine (sum_le_sum hb).trans ?_
  rw [he,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : V⊆range (J+1) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self j K).trans
      (mem_Icc.mp (mem_filter.mp hj).1).2))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have hh := harmonic_le_one_add_log (J+1)
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,
    Rat.cast_one,one_div,Nat.cast_add,Nat.cast_one] using hh

/-- Only the three centered exceptional residues are retained.
The source first-cell lower bound supplies the factor 1/K. -/
theorem harperFarBin_exceptional_harmonic {K J : ℕ} (hK : 4≤K) :
    (∑ j∈Icc 1 J,
      if |((j:ℤ).bmod K:ℝ)|<2 ∧ (K:ℝ)/4≤j then 1/(j:ℝ) else 0)
      ≤ (12/(K:ℝ))*(1+log ((J:ℝ)+1)) := by
  classical
  let F (j : ℕ) : ℝ := if |((j:ℤ).bmod K:ℝ)|<2 ∧ (K:ℝ)/4≤j then 1/(j:ℝ) else 0
  let U : Finset ℕ := {0,1,K-1}
  have hK0 : 0<K := by omega
  have hKR : (0:ℝ)<K := by exact_mod_cast hK0
  have hIn (j : ℕ) (hj : |((j:ℤ).bmod K:ℝ)|<2) : j%K∈U := by
    rw [←harperBmod_of_nat_emod j K,harperBmod_abs_eq_min _ (Nat.mod_lt j hK0)] at hj
    have h' : min (j%K) (K-j%K)<2 := by exact_mod_cast hj
    have hmod := Nat.mod_lt j hK0
    simp only [U,mem_insert,mem_singleton]
    omega
  have hterm (j : ℕ) (hj : j∈Icc 1 J) : F j≤
      ∑ r∈U,if j%K=r ∧ (K:ℝ)/4≤j then 1/(j:ℝ) else 0 := by
    dsimp [F]
    split_ifs with h
    · refine le_trans ?_ (single_le_sum (s:=U)
        (f:=fun r => if j%K=r ∧ (K:ℝ)/4≤j then 1/(j:ℝ) else 0)
        (fun r _ => by split_ifs <;> positivity) (hIn j h.1))
      rw [ite_eq_left ⟨rfl,h.2⟩]
    · exact sum_nonneg (fun r _ => by split_ifs <;> positivity)
  change (∑ j∈Icc 1 J,F j)≤_
  refine (sum_le_sum hterm).trans ?_
  rw [sum_comm]
  simp_rw [←sum_filter]
  let B := (4/(K:ℝ))*(1+log ((J:ℝ)+1))
  have hB : 0≤B := by
    have hl := log_nonneg (show 1≤(J:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) J])
    dsimp [B]
    positivity
  calc
    _ ≤ ∑ _r∈U,B := sum_le_sum (fun r _ => harperFarBin_one_exceptional_harmonic (r:=r) hK0)
    _ ≤ 3*B := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast (show U.card≤3 from by
        dsimp [U]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans_eq (by simp)) _))
    _ = _ := by dsimp [B]; ring

end
end Patience.Sharp
