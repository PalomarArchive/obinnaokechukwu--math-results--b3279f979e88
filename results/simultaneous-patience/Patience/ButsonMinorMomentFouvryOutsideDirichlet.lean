module
public import Patience.ButsonAnalyticMajorGeometry
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual rational approximant on the complement of the
source major arcs of height X^(1/10). -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

/-- The complement of the exact height-X^(1/10) major arcs admits a
reduced rational phase with denominator between X^(1/10) and
2X^(9/10), with absolute error at most 1/X. -/
theorem fouvryOutsideMajor_approximant {X : ℕ} (hX : 0<X) {θ : ℝ}
    (hθ : θ∈smoothMinorArcs true X ((X:ℝ)^((1:ℝ)/10))) :
    ∃ a q : ℕ, 0<q ∧ a≤q ∧ a.Coprime q ∧
      (X:ℝ)^((1:ℝ)/10)<q ∧ (q:ℝ)≤2*(X:ℝ)^((9:ℝ)/10) ∧
      |θ-(a:ℝ)/(q:ℝ)|≤1/(X:ℝ) := by
  let U := (X:ℝ)^((9:ℝ)/10)
  let R := ⌈U⌉₊
  let Q := (X:ℝ)^((1:ℝ)/10)
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hU : 1≤U := Real.one_le_rpow hx1 (by norm_num)
  have hR1 : 1≤R := by
    have h := hU.trans (Nat.le_ceil U)
    exact_mod_cast h
  have hR : 0<R := hR1
  obtain ⟨r,hr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  let q := r.den
  let n := r.num
  have hq : 0<q := Rat.pos r
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hrational : (r:ℝ)=(n:ℝ)/(q:ℝ) := Rat.cast_def r
  have hR0 : (0:ℝ)<(R:ℝ)+1 := by positivity
  have hscaled : |(q:ℝ)*θ-(n:ℝ)|≤1/((R:ℝ)+1) := by
    rw [hrational] at hr
    have hh := mul_le_mul_of_nonneg_left hr hq0.le
    have he : (q:ℝ)*|θ-(n:ℝ)/q|=|(q:ℝ)*θ-(n:ℝ)| := by
      rw [←abs_of_pos hq0,←abs_mul,abs_of_pos hq0]
      congr 1
      field_simp
    rw [he] at hh
    exact hh.trans_eq (by change (q:ℝ)*(1/(((R:ℝ)+1)*(q:ℝ)))=1/((R:ℝ)+1); field_simp)
  have hnlo : 0≤n := by
    have hR2 : (2:ℝ)≤(R:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hR1
    have hs := (abs_le.mp hscaled).2
    have htwo : 1/((R:ℝ)+1)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR2
    by_contra! hn
    have hc : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 by omega)
    have hθ0 : 0≤θ := hθ.1.1
    nlinarith [mul_nonneg hq0.le hθ0]
  have hnhi : n≤q := by
    have hR2 : (2:ℝ)≤(R:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hR1
    have hs := (abs_le.mp hscaled).1
    have htwo : 1/((R:ℝ)+1)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR2
    by_contra! hn
    have hc : (q:ℝ)+1≤n := by exact_mod_cast (show (q:ℤ)+1≤n by omega)
    have hθ1 : θ≤1 := hθ.1.2.le
    nlinarith [mul_le_mul_of_nonneg_left hθ1 hq0.le]
  let a := n.toNat
  have han : (a:ℤ)=n := Int.toNat_of_nonneg hnlo
  have hanR : (a:ℝ)=n := by exact_mod_cast han
  have haq : a≤q := by exact_mod_cast han ▸ hnhi
  have hca : a.Coprime q := by
    have he := congrArg Int.natAbs han
    simp only [Int.natAbs_natCast] at he
    exact he.symm ▸ r.reduced
  have hUR : U≤R := Nat.le_ceil U
  have hRx : (R:ℝ)≤2*U :=
    (Nat.ceil_lt_add_one (by linarith : 0≤U)).le.trans (by linarith)
  have hQU : Q*U=X := by
    dsimp [Q,U]
    rw [←Real.rpow_add hx,show (1:ℝ)/10+9/10=1 by norm_num,Real.rpow_one]
  have hheight : |(q:ℝ)*θ-a|≤Q/(X:ℝ) := by
    rw [hanR]
    refine hscaled.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) (show U≤(R:ℝ)+1 by linarith)).trans_eq ?_)
    rw [←hQU]
    have hQ0 : (0:ℝ)<Q := by dsimp [Q]; positivity
    field_simp [hQ0.ne']
  have hQq : Q<q := by
    by_contra! hqQ
    apply hθ.2
    rw [smoothMajorArcs_eq_biUnion X (show 0≤Q by dsimp [Q]; positivity)]
    exact Set.mem_iUnion.mpr ⟨(q,a),Set.mem_iUnion.mpr
      ⟨(mem_smoothMajorCenters (by dsimp [Q]; positivity) (q,a)).mpr ⟨hq,hqQ,haq,hca⟩,
        ⟨hθ.1,hheight⟩⟩⟩
  have hqR : (q:ℝ)≤R := by exact_mod_cast hden
  have herr : |θ-(a:ℝ)/q|≤1/(X:ℝ) := by
    rw [hanR,←hrational]
    refine hr.trans (div_le_div_of_nonneg_left (by norm_num) hx ?_)
    rw [←hQU]
    rw [mul_comm ((R:ℝ)+1)]
    exact mul_le_mul hQq.le (by linarith : U≤(R:ℝ)+1) (by linarith) (by positivity)
  exact ⟨a,q,hq,haq,hca,hQq,hqR.trans hRx,herr⟩

end
end Patience.Sharp
