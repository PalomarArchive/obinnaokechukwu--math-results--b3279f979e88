module
public import Patience.TourPadding
public import Patience.LocalRateOrder
public import Patience.TourLowerExtrema
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # The inverse-entry extrema of the manuscript's inverse corollary

The candidates are the individual absolute entries of actual inverses of
grid matrices. The square size and alphabet are fixed before the maximum.
The unimodular class is the subclass with integer determinant ±1. -/

@[expose] public section
namespace Patience
open Matrix Set Filter Real
open scoped Topology
noncomputable section

def inverseEntryValues (unitOnly : Bool) (q m : ℕ) : Set ℝ :=
  {x | ∃ (A : Grid q m m) (i j : Fin m),
    (gridPayoff A).det ≠ 0 ∧
    (unitOnly = true → |(gridPayoff A).det| = 1) ∧
    x = |(gridPayoff A)⁻¹ i j|}

def inverseGridMax (unitOnly : Bool) (q m : ℕ) : ℝ :=
  sSup (inverseEntryValues unitOnly q m)

theorem inverseEntryValues_finite (unitOnly : Bool) (q m : ℕ) :
    (inverseEntryValues unitOnly q m).Finite := by
  refine (Set.finite_range (fun u : Grid q m m × Fin m × Fin m =>
    |(gridPayoff u.1)⁻¹ u.2.1 u.2.2|)).subset ?_
  rintro x ⟨A,i,j,_,_,rfl⟩
  exact ⟨(A,i,j),rfl⟩

theorem one_mem_inverseEntryValues (unitOnly : Bool) {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    1 ∈ inverseEntryValues unitOnly q m := by
  obtain ⟨A,hA⟩ := exists_gridPayoff_eq (identity_grid (ι := Fin m) q hq)
  let i : Fin m := ⟨0,hm⟩
  exact ⟨A,i,i,by simp [hA],by simp [hA],by simp [hA]⟩

theorem inverseGridMax_isGreatest (unitOnly : Bool) {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    IsGreatest (inverseEntryValues unitOnly q m) (inverseGridMax unitOnly q m) :=
  Set.Nonempty.isGreatest_csSup ⟨1,one_mem_inverseEntryValues unitOnly hq hm⟩
    (inverseEntryValues_finite unitOnly q m)

theorem inverseGridMax_one_le (unitOnly : Bool) {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    1 ≤ inverseGridMax unitOnly q m :=
  (inverseGridMax_isGreatest unitOnly hq hm).2 (one_mem_inverseEntryValues unitOnly hq hm)

theorem inverseGridMax_unimodular_le {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    inverseGridMax true q m ≤ inverseGridMax false q m := by
  apply (inverseGridMax_isGreatest false hq hm).2
  obtain ⟨A,i,j,hA,_,he⟩ := (inverseGridMax_isGreatest true hq hm).1
  exact ⟨A,i,j,hA,by simp,he⟩

theorem abs_det_gridPayoff_ge_one {q m : ℕ} (A : Grid q m m)
    (hA : (gridPayoff A).det ≠ 0) : 1 ≤ |(gridPayoff A).det| := by
  let B : Matrix (Fin m) (Fin m) ℤ := fun i j => ((A i j).val : ℤ)
  have hB : ((B.det : ℤ) : ℝ) = (gridPayoff A).det := by
    rw [Int.cast_det]
    congr 1
  have hne : B.det ≠ 0 := by
    intro h
    exact hA (by rw [← hB,h,Int.cast_zero])
  rw [← hB, ← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |B.det| from by grind)

theorem inverseGrid_entry_upper {q m : ℕ} (A : Grid q (m+1) (m+1))
    (hA : (gridPayoff A).det ≠ 0) (i j : Fin (m+1)) :
    |(gridPayoff A)⁻¹ i j| ≤ Upper.minorBound q m := by
  let G := gridPayoff A
  let B := G.submatrix j.succAbove i.succAbove
  let F : Matrix (Fin (m+1)) (Fin m) ℝ :=
    Matrix.of (fun a b => Fin.cases (motive := fun _ => ℝ) 0 (fun k => B k b) a)
  have hF (a b) : F a b ∈ Icc 0 (q:ℝ) := by
    refine Fin.cases (by simp [F]) (fun k => ?_) a
    simpa [F,B,G,gridPayoff] using
      (show ((A (j.succAbove k) (i.succAbove b)).val : ℝ) ∈ Icc 0 (q:ℝ) from
        ⟨Nat.cast_nonneg _,by exact_mod_cast (Nat.le_of_lt_succ (A _ _).isLt)⟩)
  have hdet : |B.det| ≤ Upper.minorBound q m := by
    have hf : (Matrix.of fun (i j : Fin m) => F i.succ j - F 0 j) = B := by
      ext i j
      simp [F]
    have h := Upper.abs_det_differences_le q (Nat.cast_nonneg q) F hF
    rw [hf] at h
    exact h
  change |G⁻¹ i j| ≤ _
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_succ_eq_det_submatrix,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |(G.det)⁻¹| * |B.det| ≤ _
  rw [abs_inv]
  have hd := abs_det_gridPayoff_ge_one A hA
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd) (abs_nonneg _)).trans
    (by simpa using hdet)

theorem inverseGridMax_upper (unitOnly : Bool) {q m : ℕ} (hq : 0 < q) :
    inverseGridMax unitOnly q (m+1) ≤ Upper.minorBound q m := by
  obtain ⟨A,i,j,hA,_,he⟩ := (inverseGridMax_isGreatest unitOnly hq (Nat.succ_pos m)).1
  rw [he]
  exact inverseGrid_entry_upper A hA i j

/-- Padding the source's Euler-tour witness produces an actual unimodular
grid matrix of exactly the requested size, preserving its large entry. -/
theorem tour_inverseGridMax_lower (unitOnly : Bool) {q m r : ℕ} (hq : 0 < q)
    (hr : 4 ≤ r) (hav : Orders.Available r) (hfit : r^2+r ≤ m) :
    ((q:ℝ)*r/2)^(r*(r-1)-1) / r ≤ inverseGridMax unitOnly q m := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨H,hg,hc,_,hs⟩ := hav.real_table
    let p := m-((k+1)^2+(k+1))
    let B := Tour.padded H hg (q:ℝ) p
    have hcB : Fintype.card (((Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1)) ⊕ Fin p) = m := by
      simp [Fintype.card_sum,Fintype.card_prod,p,pow_two] at *
      omega
    let e := (Fintype.equivFinOfCardEq hcB).symm
    have hdet : |(B.submatrix e e).det| = 1 := by
      rw [Matrix.det_submatrix_equiv_self]
      exact Tour.padded_det_abs H hg hc q p
    have hne : (B.submatrix e e).det ≠ 0 := by
      intro h
      simp [h] at hdet
    have hinv : (B.submatrix e e)⁻¹ = B⁻¹.submatrix e e := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _, Matrix.submatrix_one_equiv]
      exact isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_submatrix_equiv_self] using hne)
    have hgrid : IsPayoffGrid q (B.submatrix e e) := by
      intro i j
      obtain ⟨t,ht⟩ := Tour.padded_grid H hg hc hs q hq p (e i) (e j)
      exact ⟨t.val,Nat.le_of_lt_succ t.isLt,ht⟩
    obtain ⟨A,hA⟩ := exists_gridPayoff_eq hgrid
    obtain ⟨i,j,hij⟩ := Tour.padded_inverse_amplification H hg (by omega) hc hs q p
    refine hij.trans ((inverseGridMax_isGreatest unitOnly hq (by omega)).2 ?_)
    refine ⟨A,e.symm i,e.symm j,hA ▸ hne,fun _ => hA ▸ hdet,?_⟩
    rw [hA,hinv]
    simp [B]

/-- The two literal finite maxima in Corollary 3 have the same
unconditional logarithmic asymptotic, uniformly for polynomial alphabets.
This is the tour rate, not the conditional sharp prescribed-rank rate. -/
theorem inverseGridMax_local_rate (A : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ (m:ℝ)^C → ∀ unitOnly : Bool,
      |Real.log (inverseGridMax unitOnly q m)-Upper.phi q m| ≤
        K*m/(Real.log (2*m))^A := by
  obtain ⟨D,hD,d₀,hord⟩ := TourLimit.candidate_local A
  let K := (40+3*D)*(C+2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hLinf := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_ge_atTop (max 16 d₀), TourLimit.eventually_logpow_le (A+1),
    hLinf.eventually_ge_atTop 1] with m hm hpL hL q hq hpoly u
  have hm16 : 16 ≤ m := (le_max_left ..).trans hm
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  let L := Real.log (2*(m:ℝ))
  let W := (m:ℝ)/L^A
  let M := (C+2)*L
  let Z := inverseGridMax u q m
  have hZ : 0 < Z := zero_lt_one.trans_le (inverseGridMax_one_le u hq hm0)
  change 1 ≤ L at hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [mul_pos hC hL0]
  have hroot : 1 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by
    have : (16:ℝ) ≤ m := by exact_mod_cast hm16
    linarith)
  have hsL : √(m:ℝ)*L ≤ 2*W := by
    change _ ≤ 2*((m:ℝ)/L^A)
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos hL0 _)]
    calc _ = √(m:ℝ)*L^(A+1) := by ring
         _ ≤ √(m:ℝ)*(2*√(m:ℝ)) := mul_le_mul_of_nonneg_left hpL (Real.sqrt_nonneg _)
         _ = 2*m := by nlinarith only [Real.sq_sqrt hmR.le]
  have hLW : L ≤ 2*W :=
    (by simpa using mul_le_mul_of_nonneg_right hroot hL0.le : L ≤ √(m:ℝ)*L).trans hsL
  have hsle : √(m:ℝ) ≤ m := by
    have hh := sq_sqrt hmR.le
    nlinarith [mul_nonneg (Real.sqrt_nonneg (m:ℝ)) (sub_nonneg.mpr hroot)]
  have hK2 : 2 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hD.le hC.le]
  have hb : Real.log ((q:ℝ)*√(m:ℝ)/2) ≤ M :=
    (TourLimit.log_base_le (by omega : 2≤m) (le_refl m) hq hC.le hpoly).trans
      (by dsimp [M,L]; nlinarith)
  obtain ⟨r,ha,h4,hfit,hr,hgap⟩ := hord m ((le_max_right ..).trans hm) m (le_refl m)
      (by nlinarith : m ≤ m^2)
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have htour := tour_inverseGridMax_lower u hq h4 ha (by omega : r^2+r≤m)
  have htour' : ((q:ℝ)*r/2)^(r*(r-1)-1) ≤ (r:ℝ)*Z := by
    simpa [mul_comm] using (div_le_iff₀ hr0).mp htour
  have hlow := TourLimit.finite_log_loss h4 hq hr hM hb htour'
  rw [Real.log_mul hr0.ne' hZ.ne'] at hlow
  have hlogr : Real.log r ≤ L :=
    Real.log_le_log hr0 (hr.trans (hsle.trans (by linarith)))
  change √(m:ℝ)*(√(m:ℝ)-r+1) ≤ 4*√(m:ℝ)+D*m/L^(A+1) at hgap
  have hlow' : Upper.phi q m - Real.log Z ≤ K*W := by
    calc _ ≤ 3*(√(m:ℝ)*(√(m:ℝ)-r+1))*M + L := by linarith
         _ ≤ 3*(4*√(m:ℝ)+D*m/L^(A+1))*M + L := by gcongr
         _ = 12*(C+2)*(√(m:ℝ)*L) + 3*D*(C+2)*W + L := by
           dsimp [M,W]
           rw [pow_succ]
           field_simp
           ring
         _ ≤ 12*(C+2)*(2*W)+3*D*(C+2)*W+2*W := by gcongr
         _ ≤ K*W := by dsimp [K]; nlinarith [mul_nonneg hW hC.le]
  have hup : Real.log Z ≤ Upper.phi q m + L := by
    let n := m-1
    have hn : n+1 = m := by dsimp [n]; omega
    have hU : Z ≤ Upper.minorBound q n := by
      have h := inverseGridMax_upper u (m := n) hq
      rw [hn] at h
      exact h
    have hBase : 1 ≤ (q:ℝ)/2*√(m:ℝ) := by
      have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hh' : 2 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by
        have : (16:ℝ) ≤ m := by exact_mod_cast hm16
        linarith)
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (m:ℝ))]
    have hlogbase := Real.log_nonneg hBase
    have hs0 : 0 < √(m:ℝ) := zero_lt_one.trans_le hroot
    have hU' := Real.log_le_log hZ hU
    have hminor : Upper.minorBound q n = √(m:ℝ)*((q:ℝ)/2*√(m:ℝ))^n := by
      have he : (n:ℝ)+1 = m := by exact_mod_cast hn
      simp [Upper.minorBound,he]
    rw [hminor,Real.log_mul hs0.ne' (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hBase))),
      Real.log_pow] at hU'
    have hlogS : Real.log (√(m:ℝ)) ≤ L :=
      Real.log_le_log hs0 (hsle.trans (by linarith))
    have hnr : (n:ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m 1)
    unfold Upper.phi
    rw [show (q:ℝ)*√(m:ℝ)/2 = (q:ℝ)/2*√(m:ℝ) by ring]
    linarith [mul_le_mul_of_nonneg_right hnr hlogbase]
  change |Real.log Z - Upper.phi q m| ≤ _
  have he : K*(m:ℝ)/L^A = K*W := by dsimp [W]; ring
  rw [he,abs_le]
  refine ⟨by linarith,?_⟩
  have hB := hLW.trans (mul_le_mul_of_nonneg_right hK2 hW)
  linarith

end
end Patience
