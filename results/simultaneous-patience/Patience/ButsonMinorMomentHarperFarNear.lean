module
public import Patience.ButsonMinorMomentHarperFarBinSums
public import Patience.ButsonMinorMomentHarperFarBinWeight
public import Patience.ButsonMinorMomentHarperShortAP
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The large-perturbation part inside the actual retained near arc:
group the literal shifted intervals and sum all three source terms. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The exact shifted-cell argument (4.3). Its scalar side
conditions are the actual source bounds, proved separately. -/
theorem harperFarNear_shifted_sum_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (q a K : ℕ) (η : ℝ) (S : Finset ℕ),
        0<q → q≤X → a.Coprime q → 16≤K → K≤X → 0<η →
        let M := (q:ℝ)*(X:ℝ)*η
        let Z := 1/((q:ℝ)*(K:ℝ)*η)
        (K:ℝ)/2≤M → M≤X → (q:ℝ)*y≤Z → 2*Z≤X →
        (∀ m∈S, m∈friables X y ∧ 1/(2*(q:ℝ))<(m:ℝ)*η ∧ (m:ℝ)≤(X:ℝ)/K) →
        (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
          C*((friables X y).card:ℝ)*(log (X:ℝ))^2/(K:ℝ)*
            ((q:ℝ)*(K:ℝ)*M)^(1-α) := by
  classical
  obtain ⟨C,hC,hAP⟩ := harperShortAP_polylog_actual hκ
  refine ⟨128*C,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hAP,ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with X hAP hlog hX
  dsimp only
  intro q a K η S hq hqX ha hK hKX hη hM hMX hZ hZX hS
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := log (X:ℝ)
  let M := (q:ℝ)*(X:ℝ)*η
  let Z := 1/((q:ℝ)*(K:ℝ)*η)
  let H := (q:ℝ)*(K:ℝ)*M
  let J := ⌊M⌋₊
  let W (m : ℕ) := ⌊(q:ℝ)*(K:ℝ)*η*(m:ℝ)⌋₊
  let I := (Icc 1 J).filter (fun j : ℕ => (K:ℝ)/4≤(j:ℝ))
  let G (m : ℕ) := momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))
  let Ψ : ℝ := (friables X y).card
  let A := C*Ψ*(Z/((q:ℝ)*(X:ℝ)))^α*L
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK16 : (16:ℝ)≤K := by exact_mod_cast hK
  have hK0 : (0:ℝ)<K := by linarith
  have hK' : 0<K := by omega
  have hM0 : 0<M := by dsimp [M]; positivity
  have hZ0 : 0<Z := by dsimp [Z]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have hL1 : 1≤L := hlog
  have hL0 : 0≤L := by linarith
  have hA : 0≤A := by dsimp [A,Ψ]; positivity
  have hWI (m : ℕ) (hm : m∈S) : W m∈I := by
    obtain ⟨_,hmη,hmX⟩ := hS m hm
    have hh := mul_lt_mul_of_pos_left hmη (show 0<(q:ℝ)*(K:ℝ) by positivity)
    have he : (q:ℝ)*(K:ℝ)*(1/(2*(q:ℝ)))=(K:ℝ)/2 := by field_simp
    rw [he] at hh
    have hWW := Nat.lt_floor_add_one ((q:ℝ)*(K:ℝ)*η*(m:ℝ))
    have hlow : (K:ℝ)/4≤W m := by
      change (K:ℝ)/4≤(⌊(q:ℝ)*(K:ℝ)*η*(m:ℝ)⌋₊:ℝ)
      nlinarith only [hh,hWW,hK16]
    have hW1 : 1≤W m := by exact_mod_cast (show (1:ℝ)≤W m by linarith)
    have hup : W m≤J := by
      apply Nat.floor_mono
      have hb := mul_le_mul_of_nonneg_left hmX (show 0≤(q:ℝ)*(K:ℝ)*η by positivity)
      refine hb.trans_eq ?_
      dsimp [M]
      field_simp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hW1,hup⟩,hlow⟩
  let w (j : ℕ) : ℝ :=
    if (2:ℝ)≤|((j:ℤ).bmod K:ℝ)| then 6*(q:ℝ)*(K:ℝ)/|((j:ℤ).bmod K:ℝ)|
    else (X:ℝ)*(q:ℝ)*(K:ℝ)*η/(j:ℝ)
  let P := 8*(q:ℝ)*(1+log (q:ℝ))
  have hCell (j : ℕ) (hj : j∈I) : (∑ m∈S with W m=j,G m)≤P*A+w j*A := by
    let U := S.filter (fun m => W m=j)
    have hj' : 0<j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have hB : Z≤(j:ℝ)*Z := le_mul_of_one_le_left hZ0.le (by exact_mod_cast hj')
    have hcard (c : ℕ) : ((U.filter (fun m => m ≡ c [MOD q])).card:ℝ)≤A := by
      have hsub : U.filter (fun m => m ≡ c [MOD q]) ⊆
          minorSmoothProgression X y ((j:ℝ)*Z) Z c q := by
        intro m hm
        obtain ⟨hU,hres⟩ := mem_filter.mp hm
        obtain ⟨hms,hmj⟩ := mem_filter.mp hU
        have hCellGeom := harperFarBin_phase (a:=a) hq (show 4≤K by omega) hη hmj.symm
        have hEnd : (m:ℝ)≤(j:ℝ)*Z+Z := hCellGeom.2.1.le.trans_eq (by ring)
        exact mem_filter.mpr ⟨(hS m hms).1,hCellGeom.1,hEnd,hres⟩
      exact (by exact_mod_cast card_le_card hsub :
        _≤((minorSmoothProgression X y ((j:ℝ)*Z) Z c q).card:ℝ)).trans
        (hAP c q ((j:ℝ)*Z) Z hq hZ hB hZX)
    exact harperFarBin_cell_geometric_le hq ha (show 4≤K by omega)
      hj' hη hA U (fun m hm => (mem_filter.mp hm).2.symm) hcard
  have hJ : (J:ℝ)≤M := Nat.floor_le hM0.le
  have hJX : (J:ℝ)≤X := hJ.trans hMX
  have hPI : (I.card:ℝ)≤M := by
    have h := card_filter_le (Icc 1 J) (fun j : ℕ => (K:ℝ)/4≤(j:ℝ))
    have hh : (I.card:ℝ)≤J := by
      have hc : (Icc 1 J).card=J := by rw [Nat.card_Icc]; omega
      exact_mod_cast (h.trans_eq hc)
    exact hh.trans hJ
  have hlogq : 1+log (q:ℝ)≤2*L := by
    have h := log_le_log hq0 (show (q:ℝ)≤X by exact_mod_cast hqX)
    dsimp [L] at *
    linarith
  have hlogK : 1+log (K:ℝ)≤2*L := by
    have h := log_le_log hK0 (show (K:ℝ)≤X by exact_mod_cast hKX)
    dsimp [L] at *
    linarith
  have hlogJ : 1+log ((J:ℝ)+1)≤3*L := by
    have h := log_le_log (show 0<(J:ℝ)+1 by positivity)
      (show (J:ℝ)+1≤2*(X:ℝ) by linarith [show (1:ℝ)≤X by exact_mod_cast hX])
    rw [log_mul (by norm_num) hX0.ne'] at h
    dsimp [L] at *
    linarith [log_two_lt_d9]
  have hP : (I.card:ℝ)*(P*A)≤16*(q:ℝ)*M*L*A := by
    dsimp [P]
    have hh := mul_le_mul hPI hlogq (by linarith [log_nonneg hq1]) hM0.le
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤8*(q:ℝ)*A by positivity)]
  have hNon : (∑ j∈I, if (2:ℝ)≤|((j:ℤ).bmod K:ℝ)| then
      1/|((j:ℤ).bmod K:ℝ)| else 0)≤(12*M*L)/(K:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).1)
      (fun j _ _ => by split_ifs <;> positivity)).trans ?_
    refine (harperFarBin_centered_harmonic hK').trans ?_
    have hCoef : (J:ℝ)/K+1≤3*M/(K:ℝ) := by
      apply (le_div_iff₀ hK0).2
      have he : ((J:ℝ)/K+1)*(K:ℝ)=(J:ℝ)+K := by field_simp
      rw [he]
      linarith
    exact (mul_le_mul hCoef (by linarith only [hlogK]) (by linarith [log_nonneg (show (1:ℝ)≤K by linarith)])
      (show 0≤3*M/(K:ℝ) by positivity) : _ ≤ (3*M/(K:ℝ))*(4*L)).trans_eq (by ring)
  have hEx : (∑ j∈I, if |((j:ℤ).bmod K:ℝ)|<2 then 1/(j:ℝ) else 0)≤(36*L)/(K:ℝ) := by
    dsimp [I]
    rw [Finset.sum_filter]
    have he (j : ℕ) :
        (if (K:ℝ)/4≤j then if |((j:ℤ).bmod K:ℝ)|<2 then 1/(j:ℝ) else 0 else 0)=
        (if |((j:ℤ).bmod K:ℝ)|<2 ∧ (K:ℝ)/4≤j then 1/(j:ℝ) else 0) := by
      split_ifs <;> simp_all
    simp_rw [he]
    refine (harperFarBin_exceptional_harmonic (show 4≤K by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_left hlogJ (show 0≤12/(K:ℝ) by positivity)).trans_eq (by ring)
  have hW : (∑ j∈I,w j)≤108*(q:ℝ)*M*L := by
    let f (j : ℕ) := if (2:ℝ)≤|((j:ℤ).bmod K:ℝ)| then 1/|((j:ℤ).bmod K:ℝ)| else 0
    let g (j : ℕ) := if |((j:ℤ).bmod K:ℝ)|<2 then 1/(j:ℝ) else 0
    have hw (j : ℕ) : w j=(6*(q:ℝ)*(K:ℝ))*f j+((X:ℝ)*(q:ℝ)*(K:ℝ)*η)*g j := by
      dsimp [w,f,g]
      split_ifs with h₁ h₂ <;> (try linarith) <;> ring
    simp_rw [hw,Finset.sum_add_distrib,←Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left hNon (by positivity))
      (mul_le_mul_of_nonneg_left hEx (by positivity))).trans ?_
    have he : (6*(q:ℝ)*(K:ℝ))*(12*M*L/(K:ℝ))+
        ((X:ℝ)*(q:ℝ)*(K:ℝ)*η)*(36*L/(K:ℝ)) = 72*(q:ℝ)*M*L+36*M*L := by
      dsimp [M]
      field_simp
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hq1 (show 0≤36*M*L by positivity)]
  change (∑ m∈S,G m)≤_
  rw [←sum_fiberwise_of_maps_to hWI G]
  refine (sum_le_sum hCell).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul]
  refine (add_le_add hP (mul_le_mul_of_nonneg_right hW hA)).trans ?_
  have he : (16*(q:ℝ)*M*L*A)+(108*(q:ℝ)*M*L)*A=124*(q:ℝ)*M*L*A := by ring
  rw [he]
  have hf : 124*(q:ℝ)*M*L*A≤128*(q:ℝ)*M*L*A := by
    nlinarith only [mul_nonneg (show (0:ℝ)≤q by positivity) hM0.le,
      show 0≤(q:ℝ)*M*L*A by positivity]
  refine hf.trans_eq ?_
  have hEq : Z/((q:ℝ)*(X:ℝ))=1/H := by dsimp [Z,H,M]; field_simp
  have hAlt : (q:ℝ)*M=H/(K:ℝ) := by dsimp [H]; field_simp
  change 128*(q:ℝ)*M*L*(C*Ψ*(Z/((q:ℝ)*(X:ℝ)))^α*L)=
    128*C*Ψ*L^2/(K:ℝ)*H^(1-α)
  rw [hEq]
  have hp : (1/H)^α=H^(-α) := by rw [one_div,inv_rpow hH.le,←rpow_neg hH.le]
  rw [hp]
  calc
    _ = (128*C*Ψ*L^2)*((q:ℝ)*M)*H^(-α) := by ring
    _ = _ := by rw [hAlt,rpow_sub hH,rpow_one,rpow_neg hH.le]; ring

end
end Patience.Sharp
