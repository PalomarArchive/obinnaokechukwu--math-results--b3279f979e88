module
public import Patience.ButsonMinorMomentTZPoleTail
public import Patience.ButsonMinorMomentTuranPowerSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! True near-zero multiplicities in the Thorner–Zaman §4.1
power sum, using the weaker Sós–Turán constant. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Metric Real
noncomputable section

/-- The shifted power sum with actual positive integer repetitions.
A single modulus at least one half gives the stated weaker constant. -/
private theorem source_tz_weighted_power_sum_half {ι : Type*} [DecidableEq ι]
    (V : Finset ι) (d : ι → ℕ) (z : ι → ℂ)
    (h : ∃ i∈V, 0<d i ∧ (1/2:ℝ)≤‖z i‖) (m : ℕ) :
    let N := ∑ i∈V, d i
    ∃ k : ℕ, m+1≤k ∧ k≤m+N ∧
      (1/2:ℝ)^m*(1/64:ℝ)^N*(1/2:ℝ)^k ≤ ‖∑ i∈V, (d i:ℂ)*(z i)^k‖ := by
  classical
  let U := V.sigma (fun i => range (d i))
  let N := ∑ i∈V, d i
  have hN : U.card=N := by simp [U,N]
  obtain ⟨i,hi,hdi,hzi⟩ := h
  have hp : (⟨i,0⟩ : Σ _ : ι, ℕ) ∈ U := mem_sigma.mpr ⟨hi,mem_range.mpr hdi⟩
  have hU : U.Nonempty := ⟨_,hp⟩
  let W (ij : Σ _ : ι, ℕ) := ‖z ij.1‖
  obtain ⟨ij,hij,heq⟩ := U.exists_mem_eq_sup' hU W
  have hmax (x : Σ _ : ι, ℕ) (hx : x∈U) : ‖z x.1‖≤‖z ij.1‖ := by
    change W x ≤ W ij
    rw [← heq]
    exact le_sup' W hx
  have hnorm : (1/2:ℝ)≤‖z ij.1‖ := hzi.trans (hmax _ hp)
  have h0 : 0<‖z ij.1‖ := (by norm_num : (0:ℝ)<1/2).trans_le hnorm
  let e := (U.equivFinOfCardEq hN).symm
  let v (a : Fin N) := z (e a).val.1/z ij.1
  have hV (a : Fin N) : ‖v a‖ ≤ 1 := by
    change ‖z (e a).val.1/z ij.1‖ ≤ 1
    rw [norm_div,div_le_one h0]
    exact hmax _ (e a).property
  have hTop : ∃ a, ‖v a‖=1 := by
    refine ⟨e.symm ⟨ij,hij⟩,?_⟩
    simp [v,(norm_pos_iff.mp h0)]
  obtain ⟨k,hk,hk',hkB⟩ := source_sos_turan_power_sum_radius (m:=m)
    (hN ▸ hU.card_pos) v hV hTop (δ:=1/2) (by norm_num) (by norm_num)
  have hbase : ((1-(1/2:ℝ))/32)=(1/64:ℝ) := by norm_num
  rw [hbase] at hkB
  have hu (k : ℕ) : ∑ a, v a^k = (∑ i∈V, (d i:ℂ)*(z i)^k)/(z ij.1)^k := by
    simp only [v,div_pow,← sum_div]
    congr 1
    have he := e.sum_comp (fun a : U => (z a.val.1)^k)
    rw [he]
    change (∑ a∈U.attach, (z a.val.1)^k) = _
    rw [Finset.sum_attach U (fun x => (z x.1)^k)]
    simp [U,Finset.sum_sigma,nsmul_eq_mul]
  rw [hu,norm_div,norm_pow] at hkB
  refine ⟨k,hk,hk',?_⟩
  calc
    _ ≤ (1/2:ℝ)^m*(1/64:ℝ)^N*‖z ij.1‖^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hnorm _) (by positivity)
    _ ≤ _ := (le_div_iff₀ (pow_pos h0 _)).mp hkB

/-- All actual nearby zeros, counted with precisely their analytic
multiplicities, supply a lower bound for a scaled pole power sum. -/
theorem source_tz_actual_near_pole_power :
    ∃ B : ℝ, 0<B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/64 →
      (∃ ρ : ℂ, χ.LFunction ρ=0 ∧ ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤η) →
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let d := sourceTZLocalDivisor χ t
      let V := sourceTZNearSupport χ t η
      let N := ∑ w∈V, (d w).toNat
      0<N ∧ (N:ℝ) ≤ B*(1+η*Real.log ((q:ℝ)*(|t|+4))) ∧ ∀ m : ℕ,
      ∃ k : ℕ, m+1≤k ∧ k≤m+N ∧
        (1/2:ℝ)^m*(1/64:ℝ)^N*(1/2:ℝ)^k ≤
          ‖∑ w∈V, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k‖ := by
  classical
  obtain ⟨B,hB,hCount⟩ := source_tz_tiny_disk_count
  obtain ⟨C,_hC,hMass⟩ := source_tz_actual_local_pole_mass
  refine ⟨16*B,by positivity,?_⟩
  intro q _ χ hχ t η hη hη' hzero
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let e := (1:ℂ)+(t:ℂ)*I
  let c := (3/2:ℂ)+(t:ℂ)*I
  let d := sourceTZLocalDivisor χ t
  let S := sourceTZLocalSupport χ t
  let V := sourceTZNearSupport χ t η
  let N := ∑ w∈V, (d w).toNat
  have hs : η≤1/4 := by linarith
  obtain ⟨hS,hMult,hRe,_⟩ := hMass q χ hχ t η hη hs
  change ∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0 at hS
  change ∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ) at hMult
  have hV (w : ℂ) : w∈V ↔ w∈S ∧ ‖w+(1/2:ℂ)‖≤16*η := mem_filter
  have hVc (w : ℂ) : w+c-e=w+(1/2:ℂ) := by dsimp [c,e]; ring
  have hD (w : ℂ) (hw : w∈V) : (d w).toNat=analyticOrderNatAt χ.LFunction (w+c) := by
    rw [hMult w ((hV w).mp hw).1,Int.toNat_natCast]
  have hN : (N:ℝ)≤B*(1+(16*η)*Real.log ((q:ℝ)*(|t|+4))) := by
    have hCount' := hCount q χ hχ t (16*η) (by positivity) (by linarith)
      (V.image (fun w => w+c))
      (fun ρ hρ => by
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hρ
        exact ⟨((hS w).mp ((hV w).mp hw).1).2, by rw [hVc]; exact ((hV w).mp hw).2⟩)
    rw [sum_image (fun _ _ _ _ heq => add_right_cancel heq)] at hCount'
    change (↑(∑ w∈V, (d w).toNat):ℝ) ≤ _
    rw [Nat.cast_sum]
    refine (sum_congr rfl (fun i hi => by rw [hD i hi])).trans_le hCount'
  obtain ⟨ρ,hρ,hρ'⟩ := hzero
  let w := ρ-c
  have hEq : w+c=ρ := by dsimp [w]; ring
  have hρh : ‖ρ-e‖≤η := hρ'
  have hEc : ‖e-c‖=1/2 := by
    rw [show e-c=(-(1/2:ℝ):ℂ) by dsimp [e,c]; push_cast; ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have hwS : w∈S := (hS w).mpr ⟨by
    change ‖ρ-c‖≤5/6
    rw [show ρ-c=(ρ-e)+(e-c) by ring]
    linarith [norm_add_le (ρ-e) (e-c),hρh,hEc], hEq.symm ▸ hρ⟩
  have hwV : w∈V := (hV w).mpr ⟨hwS,by rw [← hVc,hEq]; linarith⟩
  have hw0 : d w≠0 := by
    unfold S sourceTZLocalSupport at hwS
    simpa only [Set.Finite.mem_toFinset,Function.mem_support] using hwS
  have hwD : 0<(d w).toNat := by
    rw [hMult w hwS,Int.toNat_natCast]
    rw [hMult w hwS] at hw0
    exact Nat.pos_of_ne_zero (fun h => hw0 (by exact_mod_cast h))
  have hse : ‖s-e‖=η := by
    rw [show s-e=(η:ℂ) by dsimp [s,e]; push_cast; ring,Complex.norm_real,Real.norm_of_nonneg hη.le]
  have hDist : ‖s-(w+c)‖≤2*η := by
    rw [hEq,show s-ρ=(s-e)+(-(ρ-e)) by ring]
    linarith [norm_add_le (s-e) (-(ρ-e)),norm_neg (ρ-e),hse,hρh]
  have hD0 : 0<‖s-(w+c)‖ := by
    have hh := hRe w hwS
    change η≤(s-(w+c)).re at hh
    exact hη.trans_le (hh.trans (re_le_norm _))
  have hV0 : (1/2:ℝ)≤‖(η:ℂ)*(s-(w+c))⁻¹‖ := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hη.le,
      ← div_eq_mul_inv,le_div_iff₀ hD0]
    linarith
  change 0<N ∧ (N:ℝ)≤16*B*(1+η*Real.log ((q:ℝ)*(|t|+4))) ∧ _
  refine ⟨hwD.trans_le (single_le_sum (f := fun x => (d x).toNat) (fun _ _ => Nat.zero_le _) hwV),?_ ,?_⟩
  · exact hN.trans (by nlinarith)
  · intro m
    obtain ⟨k,hk,hk',hb⟩ := source_tz_weighted_power_sum_half V (fun w => (d w).toNat)
      (fun w => (η:ℂ)*(s-(w+c))⁻¹) ⟨w,hwV,hwD,hV0⟩ m
    refine ⟨k,hk,hk',hb.trans_eq ?_⟩
    congr 1
    exact sum_congr rfl (fun i hi => by
      have hnon : 0≤d i := by rw [hMult i ((hV i).mp hi).1]; positivity
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hnon])

end
end Patience.Sharp
end
