module
public import Patience.EqualizerBimatrixEquilibrium

/-! # Every bimatrix Nash pair restricts to the two-player core saddle -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι : Type*} [Fintype ι]

@[expose] public noncomputable def condition (x : Act ι → ℝ) : ι → ℝ := (mass x)⁻¹ • main x

public theorem condition_mixed {x : Act ι → ℝ} (hx : IsMixed x) (hp : 0<mass x) :
    IsMixed (condition x) := by
  constructor
  · intro i; exact mul_nonneg (inv_pos.mpr hp).le (hx.1 (.inl i))
  · change ∑ i,(mass x)⁻¹*main x i = 1
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hp.ne'

/-- Source's two extra actions and every arbitrary equilibrium. No alleged
equilibrium is required in advance to have positive total core mass. -/
public theorem extension_iff (G : Matrix ι ι ℝ) {x₀ y₀ : ι → ℝ} {v : ℝ}
    (h0 : SaddleAt G x₀ y₀ v) (hv : 0<v) (hv' : v<1)
    (huniq : ∀ x y, SaddleAt G x y v → x=x₀ ∧ y=y₀) (x y : Act ι → ℝ) :
    Nash (rowPay G) (colPay G) x y ↔ x=rowStrat x₀ v ∧ y=colStrat y₀ v := by
  constructor
  · rintro ⟨hx,hy,r,c,hr,hc⟩
    have H := system_of_best G h0 x y r c hx hy hr hc
    obtain ⟨hx0,hy0,er,ec,ex1,ex2,ey1,ey2⟩ := block_system_unique hv hv' H
    have hrow (j : ι) : v ≤ (condition x ᵥ* G) j := by
      have he := (pay_cols G x).1 j ▸ hc.1 (.inl j)
      rw [ec] at he
      rw [condition,smul_vecMul]
      change v ≤ (mass x)⁻¹*(main x ᵥ* G) j
      rw [inv_mul_eq_div,le_div_iff₀ hx0]; linarith
    have hcol (i : ι) : (G *ᵥ condition y) i ≤ v := by
      have he := (pay_rows G y).1 i ▸ hr.1 (.inl i)
      rw [er] at he
      rw [condition,mulVec_smul]
      change (mass y)⁻¹*(G *ᵥ main y) i ≤ v
      rw [inv_mul_eq_div,div_le_iff₀ hy0]; exact he
    obtain ⟨xe,ye⟩ := huniq (condition x) (condition y)
      ⟨condition_mixed hx hx0,condition_mixed hy hy0,hrow,hcol⟩
    have xsum := H.xs
    have ysum := H.ys
    rw [ex1,ex2] at xsum
    rw [ey1,ey2] at ysum
    have dx : 0<2+v := by linarith
    have dy : 0<1+2*v := by linarith
    have xm : mass x=1/(2+v) := (eq_div_iff dx.ne').mpr (by linarith)
    have ym : mass y=1/(1+2*v) := (eq_div_iff dy.ne').mpr (by linarith)
    constructor
    · funext i; rcases i with i|i
      · have hi := congrFun xe i
        change (mass x)⁻¹*x (.inl i)=x₀ i at hi
        rw [xm,one_div,inv_inv] at hi
        change _=x₀ i/(2+v); apply (eq_div_iff dx.ne').mpr; linarith
      · cases i with
        | false => exact ex1.trans xm
        | true => change _=v/(2+v); rw [ex2,xm]; ring
    · funext i; rcases i with i|i
      · have hi := congrFun ye i
        change (mass y)⁻¹*y (.inl i)=y₀ i at hi
        rw [ym,one_div,inv_inv] at hi
        change _=y₀ i/(1+2*v); apply (eq_div_iff dy.ne').mpr; linarith
      · cases i with
        | false => change _=v/(1+2*v); rw [ey1,ym]; ring
        | true => change _=v/(1+2*v); rw [ey2,ym]; ring
  · rintro ⟨rfl,rfl⟩; exact extended_nash G h0 hv

omit [Fintype ι] in
/-- A fully mixed core keeps every original and every new action live. -/
public theorem full_extension {x y : ι → ℝ} {v : ℝ} (hx : ∀ i, 0<x i)
    (hy : ∀ i, 0<y i) (hv : 0<v) :
    (∀ i, 0<rowStrat x v i) ∧ (∀ i, 0<colStrat y v i) := by
  have hd : 0<2+v := by linarith
  have he : 0<1+2*v := by linarith
  constructor
  · rintro (i|b)
    · exact div_pos (hx i) hd
    · cases b <;> exact div_pos (by first | exact hv | norm_num) hd
  · rintro (i|b)
    · exact div_pos (hy i) he
    · cases b <;> exact div_pos hv he

end Patience.Bimatrix
