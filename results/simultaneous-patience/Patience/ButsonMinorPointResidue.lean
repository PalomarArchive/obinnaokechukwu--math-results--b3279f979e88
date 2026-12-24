module
public import Patience.ButsonMinorPointBilinear
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The divisor cases of the paired rational phase in Harper §3

The extracted prime p either remains in the numerator or cancels
one p from q. The exact signed residue condition and the geometric
cap follow on the genuine shortened modulus, before smooth pair
counts are estimated. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The reduced denominator of the rational part after extracting p. -/
def minorPhaseDen (q p : ℕ) : ℕ := if p∣q then q/p else q

/-- The numerator coefficient after the same cancellation. -/
def minorPhaseNum (a q p : ℕ) : ℕ := if p∣q then a else p*a

/-- The two exact source cases, including q/p=1. -/
theorem minorPhase_reduce {a q p : ℕ} (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (z : ℤ) :
    let r := minorPhaseDen q p
    let b := minorPhaseNum a q p
    0<r ∧ r≤q ∧ b.Coprime r ∧
      (z:ℝ)*(p:ℝ)*((a:ℝ)/(q:ℝ)) = ((z:ℝ)*(b:ℝ))/(r:ℝ) := by
  dsimp [minorPhaseDen,minorPhaseNum]
  by_cases h : p∣q
  · rw [ite_eq_left h,ite_eq_left h]
    have hd := Nat.div_mul_cancel h
    have hr : 0<q/p := Nat.pos_of_ne_zero (fun hr => by rw [hr,zero_mul] at hd; omega)
    have hrq : q/p∣q := ⟨p,hd.symm⟩
    refine ⟨hr,Nat.le_of_dvd hq hrq,ha.of_dvd_right hrq,?_⟩
    have hqR : (q:ℝ)=((q/p:ℕ):ℝ)*(p:ℝ) := by exact_mod_cast hd.symm
    rw [hqR]
    have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have hr0 : ((q/p:ℕ):ℝ)≠0 := by exact_mod_cast hr.ne'
    field_simp [hp0,hr0]
  · rw [ite_eq_right h,ite_eq_right h]
    refine ⟨hq,le_rfl,?_,?_⟩
    · exact (hp.coprime_iff_not_dvd.mpr h).mul_left ha
    · push_cast
      ring

/-- In the reduced rational phase the zero residue is exactly the
signed difference divisible by r, not by the original q when p∣q. -/
theorem minorPhase_zero_divides {a q p : ℕ} (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (z : ℤ) :
    ((minorPhaseDen q p:ℕ):ℤ) ∣ z*(minorPhaseNum a q p:ℕ) ↔
      ((minorPhaseDen q p:ℕ):ℤ) ∣ z := by
  obtain ⟨_,_,hc,_⟩ := minorPhase_reduce hq hp ha z
  exact ⟨fun hh => hc.symm.isCoprime.dvd_of_dvd_mul_right hh,fun hh => dvd_mul_of_dvd_left hh _⟩

/-- Harper's geometric majorants separated into zero and nonzero
residues, using the exact extracted-prime denominator and phase. -/
theorem minorPhase_pairCap {a q p n : ℕ} (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q)
    (z : ℤ) (e : ℝ) (he : |e|≤1/(2*(q:ℝ))) :
    let r := minorPhaseDen q p
    let ξ := (z:ℝ)*(p:ℝ)*((a:ℝ)/(q:ℝ))+e
    (((r:ℕ):ℤ)∣z →
      minorGeometricCap n ξ = (if e=0 then (n:ℝ) else min (n:ℝ) (1/|e|))) ∧
    (¬ ((r:ℕ):ℤ)∣z → minorGeometricCap n ξ≤min (n:ℝ) (2*(r:ℝ))) := by
  let r := minorPhaseDen q p
  let b := minorPhaseNum a q p
  obtain ⟨hr,hrq,_,hphase⟩ := minorPhase_reduce hq hp ha z
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hqr : (r:ℝ)≤q := by exact_mod_cast hrq
  have herror : |e|≤1/(2*(r:ℝ)) :=
    he.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  dsimp only
  rw [hphase]
  obtain ⟨hzero,hnonzero⟩ := minorRationalPhase_perturb (z:=z*(b:ℤ)) hr herror
  push_cast at hzero hnonzero
  constructor
  · intro hz
    have hd := (minorPhase_zero_divides hq hp ha z).2 hz
    have h := hzero hd
    unfold minorGeometricCap
    rw [h]
    simp only [abs_eq_zero]
  · intro hz
    have hd := mt (minorPhase_zero_divides hq hp ha z).1 hz
    obtain ⟨hlo,_⟩ := hnonzero hd
    have hh := minorRationalPhase_norm_lower hr hd
    push_cast at hh
    let R := ‖((((z:ℝ)*(b:ℝ))/(r:ℝ)+e : ℝ):UnitAddCircle)‖
    have hR : 1/(2*(r:ℝ))≤R := by
      refine (le_trans ?_ hlo)
      rw [show (1:ℝ)/(2*r)=(1/(r:ℝ))/2 by ring]
      exact div_le_div_of_nonneg_right hh (by norm_num)
    have hRpos : 0<R := (by positivity : 0<1/(2*(r:ℝ))).trans_le hR
    change (if R=0 then (n:ℝ) else min (n:ℝ) (1/R)) ≤ min (n:ℝ) (2*(r:ℝ))
    rw [ite_eq_right hRpos.ne']
    apply min_le_min le_rfl
    have hP : 0<2*(r:ℝ) := by positivity
    exact (div_le_iff₀ hRpos).2 (by
      have hh := (div_le_iff₀ hP).1 hR
      simpa only [mul_comm] using hh)

/-- The literal off-zero residue-pair count, for signed differences. -/
def minorResiduePairCount (S : Finset ℕ) (r : ℕ) (b : ZMod r) : ℕ :=
  ((S ×ˢ S).filter (fun w => (w.1:ZMod r)-(w.2:ZMod r)=b)).card

/-- A weight depending only on the signed residue of the difference
can be summed by its exact residue fibers on the actual right set. -/
theorem minorResiduePairCount_sum (S : Finset ℕ) (r : ℕ) [NeZero r] (f : ZMod r → ℝ) :
    (∑ b : ZMod r, (minorResiduePairCount S r b:ℝ)*f b) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, f ((n₁:ZMod r)-(n₂:ZMod r)) := by
  classical
  have hre (b : ZMod r) : (minorResiduePairCount S r b:ℝ)*f b =
      ∑ w ∈ S ×ˢ S, if (w.1:ZMod r)-(w.2:ZMod r)=b then f b else 0 := by
    rw [← Finset.sum_filter]
    simp [minorResiduePairCount,nsmul_eq_mul]
  simp_rw [hre]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq,Finset.sum_product]

/-- The torus distance of an actual rational phase is given by the
nearer of the genuine nonnegative residue and its complement. -/
theorem minorPhase_norm_eq_residue {r : ℕ} (hr : 0<r) (z : ℤ) :
    ‖(((z:ℝ)/(r:ℝ):ℝ):UnitAddCircle)‖ =
      ((min (z:ZMod r).val (r-(z:ZMod r).val):ℕ):ℝ)/(r:ℝ) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let b := (z:ZMod r).val
  let d := z/(r:ℤ)
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have he : (b:ℤ)+(r:ℤ)*d=z := by
    dsimp [b,d]
    rw [ZMod.val_intCast,Int.emod_add_mul_ediv]
  have he' : ((z:ℝ)/(r:ℝ)) = (b:ℝ)/(r:ℝ)+(d:ℝ) := by
    have h : (b:ℝ)+(r:ℝ)*(d:ℝ)=z := by exact_mod_cast he
    rw [← h,add_div,mul_comm (r:ℝ),mul_div_cancel_right₀ _ hr0.ne']
  rw [he',AddCircle.coe_add]
  have hd : ((d:ℝ):UnitAddCircle)=0 := by simp
  rw [hd,add_zero]
  have hb : b<r := (z:ZMod r).val_lt
  exact (by simpa only [mul_one,one_mul,Nat.mod_eq_of_lt hb] using
    (AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=b) (n:=r)))

/-- The exact off-zero kernel after a phase perturbation admissible
on the reduced modulus. The inverse distance uses the genuine
centered residue, not just the coarser 1/r lower bound. -/
theorem minorPhase_geometricCap_offzero {r n : ℕ} (hr : 0<r) (z : ℤ)
    (hz : ¬(r:ℤ)∣z) {e : ℝ} (he : |e|≤1/(2*(r:ℝ))) :
    minorGeometricCap n ((z:ℝ)/(r:ℝ)+e) ≤
      min (n:ℝ) (2*(r:ℝ)/((min (z:ZMod r).val (r-(z:ZMod r).val):ℕ):ℝ)) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let b := (z:ZMod r).val
  let d := min b (r-b)
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hb : 0<b := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z r).mp ((ZMod.val_eq_zero _).mp h))
  have hbl : b<r := (z:ZMod r).val_lt
  have hd : (0:ℝ)<d := by exact_mod_cast (lt_min hb (Nat.sub_pos_of_lt hbl))
  obtain ⟨hlo,_⟩ := (minorRationalPhase_perturb (z:=z) hr he).2 hz
  rw [minorPhase_norm_eq_residue hr z] at hlo
  let R := ‖((((z:ℝ)/(r:ℝ))+e : ℝ):UnitAddCircle)‖
  have hR : (d:ℝ)/(2*r)≤R := by
    rw [show (d:ℝ)/(2*r)=((d:ℝ)/r)/2 by ring]
    exact hlo
  have hR0 : 0<R := (by positivity : 0<(d:ℝ)/(2*r)).trans_le hR
  change minorGeometricCap n ((z:ℝ)/(r:ℝ)+e) ≤ min (n:ℝ) (2*(r:ℝ)/(d:ℝ))
  change (if R=0 then (n:ℝ) else min (n:ℝ) (1/R)) ≤ _
  rw [ite_eq_right hR0.ne']
  refine min_le_min le_rfl ((div_le_div_iff₀ hR0 hd).2 ?_)
  exact (by
    simpa only [one_mul,mul_comm] using (div_le_iff₀ (mul_pos (by norm_num) hr0)).1 hR)

/-- Harmonic estimate for all genuine nonzero residues. This is the
finite summation used after regrouping the S₁ branches. -/
theorem minorCenteredResidue_harmonic (r : ℕ) (hr : 0<r) :
    (∑ b ∈ Finset.Ico 1 r, (r:ℝ)/(min b (r-b):ℕ)) ≤
      2*(r:ℝ)*(1+log (r:ℝ)) := by
  classical
  let S := Finset.Ico 1 r
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hswap : (∑ b ∈ S, (r:ℝ)/(r-b:ℕ)) = ∑ b ∈ S, (r:ℝ)/b := by
    apply Finset.sum_bij (fun b _ => r-b)
    · intro b hb
      have h := Finset.mem_Ico.mp hb
      apply Finset.mem_Ico.mpr
      omega
    · intro b hb c hc hh
      obtain ⟨_,_⟩ := Finset.mem_Ico.mp hb
      obtain ⟨_,_⟩ := Finset.mem_Ico.mp hc
      omega
    · intro b hb
      obtain ⟨_,_⟩ := Finset.mem_Ico.mp hb
      exact ⟨r-b,Finset.mem_Ico.mpr (by omega),by omega⟩
    · intro b hb
      rfl
  have hharm : (∑ b ∈ S, ((b:ℝ))⁻¹) ≤ 1+log (r:ℝ) := by
    by_cases hsmall : r=1
    · subst r; dsimp [S]; simp
    · have hpos : (0:ℝ)<(r-1:ℕ) := by exact_mod_cast (show 0<r-1 by omega)
      have he : (∑ b ∈ S, ((b:ℝ))⁻¹) = (harmonic (r-1) : ℝ) := by
        dsimp [S]
        rw [Finset.sum_Ico_eq_sum_range,harmonic]
        push_cast
        simp only [add_comm (1:ℝ)]
      rw [he]
      have hle : ((r-1:ℕ):ℝ)≤(r:ℝ) := by exact_mod_cast Nat.sub_le r 1
      exact (harmonic_le_one_add_log _).trans (add_le_add_right (log_le_log hpos hle) _)
  calc
    _ ≤ ∑ b ∈ S, ((r:ℝ)/b + (r:ℝ)/(r-b:ℕ)) := by
      apply Finset.sum_le_sum
      intro b hb
      have h := Finset.mem_Ico.mp hb
      by_cases hle : b≤r-b
      · rw [min_eq_left hle]
        exact le_add_of_nonneg_right (div_nonneg hr0.le (by positivity))
      · rw [min_eq_right (le_of_not_ge hle)]
        exact le_add_of_nonneg_left (div_nonneg hr0.le (by positivity))
    _ = 2*(r:ℝ)*(∑ b ∈ S, ((b:ℝ))⁻¹) := by
      rw [Finset.sum_add_distrib,hswap]
      simp only [div_eq_mul_inv,← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hharm (by positivity)

/-- Residue cap used in the offzero component, zero at the excluded
residue. The actual geometric cap in the previous theorem is at
most this phase-only majorant. -/
def minorOffResidueWeight (r : ℕ) (b : ZMod r) : ℝ :=
  if b=0 then 0 else 2*(r:ℝ)/(min b.val (r-b.val):ℕ)

theorem minorOffResidueWeight_summation {r : ℕ} (hr : 0<r) [NeZero r] :
    (∑ b : ZMod r, minorOffResidueWeight r b) ≤
      4*(r:ℝ)*(1+log (r:ℝ)) := by
  classical
  have he : (∑ b : ZMod r, minorOffResidueWeight r b) =
      ∑ k ∈ Finset.Ico 1 r, 2*(r:ℝ)/(min k (r-k):ℕ) := by
    have he' (b : ZMod r) : minorOffResidueWeight r b =
      if b≠0 then 2*(r:ℝ)/(min b.val (r-b.val):ℕ) else 0 := by
      by_cases hb : b=0 <;> simp [minorOffResidueWeight,hb]
    simp_rw [he']
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun b _ => b.val)
    · intro b hb
      have h := (Finset.mem_filter.mp hb).2
      apply Finset.mem_Ico.mpr
      exact ⟨Nat.pos_of_ne_zero (fun hz => h ((ZMod.val_eq_zero b).mp hz)), b.val_lt⟩
    · intro b _ c _ he
      exact ZMod.val_injective r he
    · intro k hk
      obtain ⟨hk0,hkr⟩ := Finset.mem_Ico.mp hk
      have hv : (k:ZMod r).val=k := ZMod.val_natCast_of_lt hkr
      refine ⟨(k:ZMod r),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hv⟩
      intro h
      rw [h,ZMod.val_zero] at hv
      omega
    · intro b hb
      rfl
  rw [he]
  calc
    _ = 2*(∑ k ∈ Finset.Ico 1 r,(r:ℝ)/(min k (r-k):ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [mul_div_assoc]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (minorCenteredResidue_harmonic r hr)
        (by norm_num : (0:ℝ)≤2)
      linarith only [hh]

/-- The S₁ off-zero component is linear in a bound for each actual
off-zero pair fiber, with the full harmonic summation accounted for.
The uniform arithmetic pair-fiber bound is a separate source claim. -/
theorem minorOffResiduePair_weighted_le (S : Finset ℕ) {r : ℕ} (hr : 0<r) [NeZero r]
    {A : ℝ} (hA : 0≤A) (hpair : ∀ b : ZMod r, b≠0 → (minorResiduePairCount S r b:ℝ)≤A) :
    (∑ n₁ ∈ S, ∑ n₂ ∈ S, minorOffResidueWeight r ((n₁:ZMod r)-(n₂:ZMod r))) ≤
      A*(4*(r:ℝ)*(1+log (r:ℝ))) := by
  rw [← minorResiduePairCount_sum S r (minorOffResidueWeight r)]
  calc
    _ ≤ ∑ b : ZMod r, A*minorOffResidueWeight r b := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : b=0
      · simp [minorOffResidueWeight,hb]
      · exact mul_le_mul_of_nonneg_right (hpair b hb)
          (by simp only [minorOffResidueWeight,ite_eq_right hb]; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (minorOffResidueWeight_summation hr) hA

end
end Patience.Sharp
