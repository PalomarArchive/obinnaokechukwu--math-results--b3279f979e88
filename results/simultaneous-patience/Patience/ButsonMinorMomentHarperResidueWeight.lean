module
public import Patience.ButsonMinorMomentHarperFarPair
public import Patience.ButsonMinorPointResidue

/-! The common nonzero-residue harmonic weight in both regions
of Harper Proposition 4. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The source nonzero-residue geometric weight under a uniformly
small perturbation, using the centered residue and not merely 1/q. -/
theorem harperResidue_kernel_le {q X m : ℕ} (hq : 0<q)
    (z : ℤ) (hz : ¬(q:ℤ)∣z) {e : ℝ} (he : |e|≤3/(4*(q:ℝ))) :
    momentIntervalKernel 1 (X/m+1) ((z:ℝ)/q+e) ≤
      4*(q:ℝ)/((min (z:ZMod q).val (q-(z:ZMod q).val):ℕ):ℝ) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let d := min (z:ZMod q).val (q-(z:ZMod q).val)
  let p : UnitAddCircle := (((z:ℝ)/q:ℝ):UnitAddCircle)
  let u : UnitAddCircle := (e:UnitAddCircle)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hp := minorRationalPhase_norm_lower hq hz
  change 1/(q:ℝ)≤‖p‖ at hp
  have hu : ‖u‖≤|e| := by
    by_cases hh : |e|≤1/2
    · exact ((AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 (by simpa using hh)).le
    · have hx := AddCircle.norm_le_half_period (x:=u) (1:ℝ) one_ne_zero
      simpa only [abs_one] using hx.trans (by simpa only [abs_one] using (lt_of_not_ge hh).le)
  have hpU := norm_sub_le (p+u) u
  rw [add_sub_cancel_right] at hpU
  have hquarter : ‖p‖/4≤‖p+u‖ := by
    have hE : 3/(4*(q:ℝ))≤3*‖p‖/4 := by
      rw [show (3:ℝ)/(4*q)=(3/4)*(1/q) by ring]
      linarith only [mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤3/4)]
    linarith only [hpU,hu,he,hE]
  have hd : ‖p‖=(d:ℝ)/(q:ℝ) := minorPhase_norm_eq_residue hq z
  have hd0 : 0<(d:ℝ) := by
    rw [hd] at hp
    exact (div_pos_iff_of_pos_right hq0).mp ((one_div_pos.mpr hq0).trans_le hp)
  have hpos : 0<‖p+u‖ := by
    rw [hd] at hquarter
    exact (show 0<(d:ℝ)/(q:ℝ)/4 by positivity).trans_le hquarter
  unfold momentIntervalKernel
  rw [AddCircle.coe_add]
  change (if ‖p+u‖=0 then _ else _)≤_
  rw [ite_eq_right hpos.ne']
  refine (min_le_right _ _).trans ?_
  apply (div_le_div_iff₀ hpos hd0).2
  rw [hd] at hquarter
  have hh := (div_le_iff₀ (show (0:ℝ)<q by exact hq0)).1
    (show (d:ℝ)/(q:ℝ)≤4*‖p+u‖ by linarith)
  nlinarith only [hh]

/-- Summing a centered-residue weight under one uniform translated
progression bound costs at most the actual harmonic sum. -/
theorem harperResidue_weighted_le {q : ℕ} (hq : 0<q) (a : ℕ) (ha : a.Coprime q)
    (b : ℤ) (S : Finset ℕ) {A : ℝ} (hA : 0≤A)
    (hzero : ∀ m∈S, ¬(q:ℤ)∣(a:ℤ)*(m:ℤ)+b)
    (hcard : ∀ c : ℕ, ((S.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A) :
    (∑ m∈S,
      (q:ℝ)/((min (((a:ℤ)*(m:ℤ)+b):ZMod q).val
        (q-(((a:ℤ)*(m:ℤ)+b):ZMod q).val):ℕ):ℝ)) ≤
      (2*(q:ℝ)*(1+log (q:ℝ)))*A := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let g (m : ℕ) := (((a:ℤ)*(m:ℤ)+b):ZMod q).val
  let F (r : ℕ) := (q:ℝ)/((min r (q-r):ℕ):ℝ)
  let U := Ico 1 q
  have hg (m : ℕ) (hm : m∈S) : g m∈U := by
    apply mem_Ico.mpr
    refine ⟨?_,ZMod.val_lt _⟩
    have h := hzero m hm
    have h' : g m≠0 := by
      intro hh
      apply h
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      apply (ZMod.val_eq_zero _).mp
      simpa only [g,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hh
    omega
  have hSame (m n : ℕ) (h : g m=g n) : m ≡ n [MOD q] := by
    have hh := (ZMod.val_injective q) h
    have hh' : (a:ZMod q)*(m:ZMod q)+(b:ZMod q)=(a:ZMod q)*(n:ZMod q)+(b:ZMod q) := by
      simpa only [Int.cast_natCast] using hh
    have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
    exact (ZMod.natCast_eq_natCast_iff m n q).mp
      (hu.mul_left_cancel (add_right_cancel hh'))
  have hcount (r : ℕ) : ((S.filter (fun m => g m=r)).card:ℝ)≤A := by
    by_cases h : ∃ m∈S,g m=r
    · obtain ⟨m,hm,hr⟩ := h
      refine le_trans ?_ (hcard m)
      have hInc : (S.filter (fun n => g n=r)) ⊆ S.filter (fun n => n ≡ m [MOD q]) := by
        intro n hn
        obtain ⟨hnS,hnr⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hnS,hSame n m (hnr.trans hr.symm)⟩
      exact_mod_cast card_le_card hInc
    · have he : (S.filter (fun m => g m=r))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        exact h ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
      simpa [he] using hA
  change (∑ m∈S,F (g m))≤_
  rw [←sum_fiberwise_of_maps_to hg (fun m => F (g m))]
  have hf (r : ℕ) : (∑ m∈S with g m=r,F (g m)) = ((S.filter (fun m => g m=r)).card:ℝ)*F r := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun m hm => congrArg F (mem_filter.mp hm).2)
  simp_rw [hf]
  refine (sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hcount r)
    (show 0≤F r by dsimp [F]; positivity))).trans ?_
  rw [←mul_sum]
  have hh := minorCenteredResidue_harmonic q hq
  exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by ring)

end
end Patience.Sharp
