module
public import Patience.ButsonMinorMomentHarperFarBins

/-! The three exact geometric contributions in a single
Harper equation (4.3) shifted interval. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem harperZeroResidue_fiber_le {q : ℕ} (_hq : 0<q) (a : ℕ)
    (ha : a.Coprime q) (b : ℤ) (S : Finset ℕ) {A : ℝ} (hA : 0≤A)
    (hcard : ∀ c : ℕ, ((S.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A) :
    ((S.filter (fun m : ℕ => (q:ℤ)∣(a:ℤ)*(m:ℤ)+b)).card:ℝ)≤A := by
  classical
  by_cases h : ∃ m∈S,(q:ℤ)∣(a:ℤ)*(m:ℤ)+b
  · obtain ⟨m,hm,hd⟩ := h
    have hsub : (S.filter (fun n : ℕ => (q:ℤ)∣(a:ℤ)*(n:ℤ)+b)) ⊆
        S.filter (fun n => n ≡ m [MOD q]) := by
      intro n hn
      obtain ⟨hnS,hnd⟩ := mem_filter.mp hn
      have hn0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnd
      have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at hn0 hm0
      have he := add_right_cancel (hn0.trans hm0.symm)
      have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
      exact mem_filter.mpr ⟨hnS,(ZMod.natCast_eq_natCast_iff n m q).mp (hu.mul_left_cancel he)⟩
    exact (by exact_mod_cast card_le_card hsub :
      ((S.filter (fun n : ℕ => (q:ℤ)∣(a:ℤ)*(n:ℤ)+b)).card:ℝ)≤
      (S.filter (fun n => n ≡ m [MOD q])).card).trans (hcard m)
  · have hEmpty : S.filter (fun m : ℕ => (q:ℤ)∣(a:ℤ)*(m:ℤ)+b)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact h ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
    simpa [hEmpty] using hA

/-- The unweighted count in a single cell may be supplied by the
actual progression estimate. All three kernel weights are proved. -/
theorem harperFarBin_cell_geometric_le {q a K j X : ℕ}
    (hq : 0<q) (ha : a.Coprime q) (hK : 4≤K) (hj : 0<j)
    {η A : ℝ} (hη : 0<η) (hA : 0≤A) (S : Finset ℕ)
    (hS : ∀ m∈S, j=⌊(q:ℝ)*(K:ℝ)*η*(m:ℝ)⌋₊)
    (hcard : ∀ c : ℕ, ((S.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A) :
    let k : ℤ := (j:ℤ).bmod K
    (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
      8*(q:ℝ)*(1+log (q:ℝ))*A +
        (if (2:ℝ)≤|(k:ℝ)| then 6*(q:ℝ)*(K:ℝ)/|(k:ℝ)|
         else (X:ℝ)*(q:ℝ)*(K:ℝ)*η/(j:ℝ))*A := by
  classical
  dsimp only
  let k := (j:ℤ).bmod K
  let b := (j:ℤ).bdiv K
  let U := S.filter (fun m : ℕ => (q:ℤ)∣(a:ℤ)*(m:ℤ)+b)
  let V := S.filter (fun m : ℕ => ¬(q:ℤ)∣(a:ℤ)*(m:ℤ)+b)
  let G (m : ℕ) := momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hj0 : (0:ℝ)<j := by exact_mod_cast hj
  have hUse (m : ℕ) : m∈U → m∈S := fun h => (mem_filter.mp h).1
  have hVse (m : ℕ) : m∈V → m∈S := fun h => (mem_filter.mp h).1
  have hVc (c : ℕ) : ((V.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A := by
    refine le_trans ?_ (hcard c)
    exact_mod_cast card_le_card (fun m hm => mem_filter.mpr
      ⟨hVse m (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩)
  have hNv : (∑ m∈V,G m)≤8*(q:ℝ)*(1+log (q:ℝ))*A := by
    let F (m : ℕ) := (q:ℝ)/((min (((a:ℤ)*(m:ℤ)+b):ZMod q).val
      (q-(((a:ℤ)*(m:ℤ)+b):ZMod q).val):ℕ):ℝ)
    have hgt (m : ℕ) (hm : m∈V) : G m≤4*F m := by
      obtain ⟨_,_,heq,he,_⟩ := harperFarBin_phase hq hK hη (hS m (hVse m hm))
      have h := harperResidue_kernel_le (X:=X) (m:=m) hq _ (mem_filter.mp hm).2 he
      rw [←heq] at h
      exact h.trans_eq (by simp only [F,Int.cast_add,Int.cast_mul,Int.cast_natCast]; ring)
    have hh : (∑ m∈V,F m)≤(2*(q:ℝ)*(1+log (q:ℝ)))*A := by
      simpa only [F,Int.cast_add,Int.cast_mul,Int.cast_natCast] using
        harperResidue_weighted_le hq a ha b V hA (fun m hm => (mem_filter.mp hm).2) hVc
    refine (sum_le_sum hgt).trans ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring)
  let H := if (2:ℝ)≤|(k:ℝ)| then 6*(q:ℝ)*(K:ℝ)/|(k:ℝ)|
    else (X:ℝ)*(q:ℝ)*(K:ℝ)*η/(j:ℝ)
  have hH : 0≤H := by dsimp [H]; split_ifs <;> positivity
  have hu (m : ℕ) (hm : m∈U) : G m≤H := by
    let z : ℤ := (a:ℤ)*(m:ℤ)+b
    let e : ℝ := (m:ℝ)*η-(b:ℝ)/(q:ℝ)
    obtain ⟨hmZ,_,hφ,he,hδ⟩ := harperFarBin_phase hq hK hη (hS m (hUse m hm))
    have hm0 : (0:ℝ)<m := (show 0<(j:ℝ)*(1/((q:ℝ)*(K:ℝ)*η)) by positivity).trans_le hmZ
    have hmNat : 0<m := by exact_mod_cast hm0
    dsimp only [H,G]
    split_ifs with hk
    · have hRat : ((((z:ℝ)/(q:ℝ)):ℝ):UnitAddCircle)=0 := by
        obtain ⟨d,hd⟩ := (mem_filter.mp hm).2
        rw [show z=(q:ℤ)*d from hd]
        push_cast
        rw [mul_comm,mul_div_cancel_right₀ _ hq0.ne']
        simp
      have he' : |e|≤3/4 := he.trans (by
        apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*q) (by norm_num : (0:ℝ)<4)).2
        linarith)
      have hn := harperFarBin_small_phase_norm_lower he'
      have hh := hδ hk
      change |(k:ℝ)|/(2*(q:ℝ)*(K:ℝ))≤|e| at hh
      have hk0 : 0 < |(k:ℝ)| := by linarith
      have hPower : |(k:ℝ)|/(6*(q:ℝ)*(K:ℝ))≤‖(e:UnitAddCircle)‖ := by
        have heq : |(k:ℝ)|/(6*(q:ℝ)*(K:ℝ))=(|(k:ℝ)|/(2*(q:ℝ)*(K:ℝ)))/3 := by ring
        rw [heq]
        exact (div_le_div_of_nonneg_right hh (by norm_num)).trans hn
      have hNorm : 0<‖(e:UnitAddCircle)‖ := (by positivity : 0 < |(k:ℝ)|/(6*(q:ℝ)*(K:ℝ))).trans_le hPower
      change (m:ℝ)*((a:ℝ)/q+η)=(z:ℝ)/q+e at hφ
      rw [hφ,momentIntervalKernel,AddCircle.coe_add,hRat,zero_add,ite_eq_right hNorm.ne']
      refine (min_le_right _ _).trans ?_
      apply (div_le_div_iff₀ hNorm hk0).2
      exact by nlinarith only [(div_le_iff₀ (show 0<6*(q:ℝ)*(K:ℝ) by positivity)).1 hPower]
    · have hKernel := momentIntervalKernel_le_length 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))
      rw [Nat.add_sub_cancel] at hKernel
      have hNat : ((X/m:ℕ):ℝ)≤(X:ℝ)/m := by
        apply (le_div_iff₀ hm0).2
        exact_mod_cast Nat.div_mul_le_self X m
      refine (hKernel.trans hNat).trans ?_
      have hh : (X:ℝ)/m ≤ (X:ℝ)/((j:ℝ)*(1/((q:ℝ)*(K:ℝ)*η))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmZ
      exact hh.trans_eq (by field_simp)
  have hUterm : (∑ m∈U,G m)≤H*A := by
    rw [mul_comm H]
    have hh := harperZeroResidue_fiber_le hq a ha b S hA hcard
    refine (sum_le_sum hu).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hh hH
  change (∑ m∈S,G m)≤_+H*A
  have htotal : (∑ m∈U,G m)+(∑ m∈V,G m)=(∑ m∈S,G m) :=
    sum_filter_add_sum_filter_not S (fun m : ℕ => (q:ℤ)∣(a:ℤ)*(m:ℤ)+b) G
  rw [←htotal,add_comm]
  exact add_le_add hNv hUterm

end
end Patience.Sharp
