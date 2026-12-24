module
public import Patience.ButsonMinorMomentFouvryOutsideDirichlet
public import Patience.ButsonMinorMomentKernel

/-! Exact real-width Dirichlet reduction and geometric phase
wrapping in Harper Proposition 3. -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

/-- The denominator is bounded by the real cap U and the error
by 1/(qU), with the actual reduced numerator in [0,q]. -/
theorem harperDirichlet_approximation {U θ : ℝ} (hU : 1≤U)
    (hθ : θ∈Ico (0:ℝ) 1) :
    ∃ a q : ℕ, 0<q ∧ a≤q ∧ a.Coprime q ∧ (q:ℝ)≤U ∧
      |θ-(a:ℝ)/(q:ℝ)|≤1/((q:ℝ)*U) := by
  let R := ⌊U⌋₊
  have hR1 : 1≤R := Nat.le_floor (by simpa using hU : ((1:ℕ):ℝ)≤U)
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
    have hθ0 : 0≤θ := hθ.1
    nlinarith [mul_nonneg hq0.le hθ0]
  have hnhi : n≤q := by
    have hR2 : (2:ℝ)≤(R:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hR1
    have hs := (abs_le.mp hscaled).1
    have htwo : 1/((R:ℝ)+1)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR2
    by_contra! hn
    have hc : (q:ℝ)+1≤n := by exact_mod_cast (show (q:ℤ)+1≤n by omega)
    have hθ1 : θ≤1 := hθ.2.le
    nlinarith [mul_le_mul_of_nonneg_left hθ1 hq0.le]
  let a := n.toNat
  have han : (a:ℤ)=n := Int.toNat_of_nonneg hnlo
  have hanR : (a:ℝ)=n := by exact_mod_cast han
  have haq : a≤q := by exact_mod_cast han ▸ hnhi
  have hca : a.Coprime q := by
    have he := congrArg Int.natAbs han
    simp only [Int.natAbs_natCast] at he
    exact he.symm ▸ r.reduced
  have hqR : (q:ℝ)≤R := by exact_mod_cast hden
  have hRU : (R:ℝ)≤U := Nat.floor_le (by linarith)
  have hU0 : 0<U := by linarith
  have hUR : U≤(R:ℝ)+1 := (Nat.lt_floor_add_one U).le
  refine ⟨a,q,hq,haq,hca,hqR.trans hRU,?_⟩
  rw [hanR,←hrational]
  exact hr.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by rw [mul_comm ((R:ℝ)+1)]; exact mul_le_mul_of_nonneg_left hUR hq0.le))

/-- The actual circle geometric kernel is unchanged by an integer
translation of a real phase. -/
theorem harperKernel_natMul_add_int (A B m : ℕ) (θ : ℝ) (z : ℤ) :
    momentIntervalKernel A B ((m:ℝ)*(θ+z)) = momentIntervalKernel A B ((m:ℝ)*θ) := by
  have hz : (((m:ℝ)*(z:ℝ):ℝ):UnitAddCircle)=0 := by
    rw [show (m:ℝ)*(z:ℝ)=((m:ℤ)*z) • (1:ℝ) by simp [zsmul_eq_mul],
      AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  unfold momentIntervalKernel
  rw [mul_add,AddCircle.coe_add,hz,add_zero]

end
end Patience.Sharp
