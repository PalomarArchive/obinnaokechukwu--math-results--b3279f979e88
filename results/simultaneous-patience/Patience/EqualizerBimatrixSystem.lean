module
public import Patience.EqualizerBimatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The six block masses at a bimatrix equilibrium -/
open Matrix
open scoped BigOperators Matrix
namespace Patience.Bimatrix
variable {ι : Type*} [Fintype ι]

private theorem weighted_constant (x a : ι → ℝ) (r : ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0<x i → a i=r) : x ⬝ᵥ a = (∑ i,x i)*r := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rcases (hx i).eq_or_lt with hh|hh
  · rw [← hh]; simp
  · rw [h i hh]

/-- One scalar system retains all support conditions for the two singleton
actions. The weighted core identity follows by evaluating the same core
interaction on the two sides. -/
public structure BlockSystem (x0 x1 x2 y0 y1 y2 r c v : ℝ) : Prop where
  xn : 0≤x0 ∧ 0≤x1 ∧ 0≤x2
  yn : 0≤y0 ∧ 0≤y1 ∧ 0≤y2
  xs : x0+x1+x2=1
  ys : y0+y1+y2=1
  row0 : v*y0 ≤ r
  col0 : (1-v)*x0+x2 ≤ c
  row1 : y1≤r
  row2 : y2≤r
  col1 : x0≤c
  col2 : x1≤c
  row1tight : 0<x1 → y1=r
  row2tight : 0<x2 → y2=r
  col1tight : 0<y1 → x0=c
  col2tight : 0<y2 → x1=c
  coreTotal : x0*r+y0*c=y0*(x0+x2)

public theorem system_of_best (G : Matrix ι ι ℝ) {x₀ y₀ : ι → ℝ} {v : ℝ}
    (h0 : SaddleAt G x₀ y₀ v) (x y : Act ι → ℝ) (r c : ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hr : best x (rowPay G *ᵥ y) r) (hc : best y (x ᵥ* colPay G) c) :
    BlockSystem (mass x) (x (.inr false)) (x (.inr true)) (mass y) (y (.inr false)) (y (.inr true)) r c v := by
  let xm := main x
  let ym := main y
  have hxm (i : ι) : 0 ≤ xm i := hx.1 (.inl i)
  have hym (i : ι) : 0 ≤ ym i := hy.1 (.inl i)
  have hrr (i : ι) : (G *ᵥ ym) i ≤ r := (pay_rows G y).1 i ▸ hr.1 (.inl i)
  have hcc (j : ι) : mass x-(xm ᵥ* G) j+x (.inr true) ≤ c := (pay_cols G x).1 j ▸ hc.1 (.inl j)
  have ltRow : v*mass y ≤ x₀ ⬝ᵥ (G *ᵥ ym) := by
    rw [dotProduct_mulVec,show mass y=∑ j,ym j from rfl,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h0.2.2.1 j) (hym j)
  have upRow : x₀ ⬝ᵥ (G *ᵥ ym) ≤ r := by
    calc _ ≤ ∑ i,x₀ i*r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrr i) (h0.1.1 i)
         _ = r := by rw [← Finset.sum_mul,h0.1.2,one_mul]
  have upCol : (xm ᵥ* G) ⬝ᵥ y₀ ≤ mass x*v := by
    rw [← dotProduct_mulVec,show mass x=∑ i,xm i from rfl,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h0.2.2.2 i) (hxm i)
  have loCol : mass x+x (.inr true)-c ≤ (xm ᵥ* G) ⬝ᵥ y₀ := by
    calc _ = ∑ j,(mass x+x (.inr true)-c)*y₀ j := by rw [← Finset.mul_sum,h0.2.1.2,mul_one]
         _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by linarith [hcc j]) (h0.2.1.1 j)
  have hrow : xm ⬝ᵥ (G *ᵥ ym) = mass x*r := weighted_constant xm _ r hxm
    (fun i hi => (pay_rows G y).1 i ▸ hr.2 (.inl i) hi)
  have hcol : ym ⬝ᵥ (xm ᵥ* G) = mass y*(mass x+x (.inr true)-c) := by
    apply weighted_constant ym _ _ hym
    intro j hj
    have he := (pay_cols G x).1 j ▸ hc.2 (.inl j) hj
    linarith
  have he : xm ⬝ᵥ (G *ᵥ ym) = ym ⬝ᵥ (xm ᵥ* G) := (dotProduct_mulVec ..).trans (dotProduct_comm ..)
  refine ⟨⟨mass_nn hx,hx.1 _,hx.1 _⟩,⟨mass_nn hy,hy.1 _,hy.1 _⟩,mass_split hx,mass_split hy,
    ltRow.trans upRow,by linarith [loCol.trans upCol],?_,?_,?_,?_,?_,?_,?_,?_,by linarith [hrow,hcol,he]⟩
  · exact (pay_rows G y).2 false ▸ hr.1 _
  · exact (pay_rows G y).2 true ▸ hr.1 _
  · exact (pay_cols G x).2.1 ▸ hc.1 _
  · exact (pay_cols G x).2.2 ▸ hc.1 _
  · intro hi; exact (pay_rows G y).2 false ▸ hr.2 _ hi
  · intro hi; exact (pay_rows G y).2 true ▸ hr.2 _ hi
  · intro hi; exact (pay_cols G x).2.1 ▸ hc.2 _ hi
  · intro hi; exact (pay_cols G x).2.2 ▸ hc.2 _ hi

/-- No mass may escape from either core, even at a Nash equilibrium
initially allowed to omit arbitrary actions. -/
public theorem block_system_unique {x0 x1 x2 y0 y1 y2 r c v : ℝ} (hv : 0<v) (hv' : v<1)
    (H : BlockSystem x0 x1 x2 y0 y1 y2 r c v) :
    0<x0 ∧ 0<y0 ∧ r=v*y0 ∧ c=(1-v)*x0+x2 ∧ x1=x0 ∧ x2=v*x0 ∧ y1=v*y0 ∧ y2=v*y0 := by
  obtain ⟨⟨hx0,hx1,hx2⟩,⟨hy0,hy1,hy2⟩,hxs,hys,hr0,hc0,hr1,hr2,hc1,hc2,hr1t,hr2t,hc1t,hc2t,hs⟩ := H
  have hr : 0<r := by
    by_contra! h
    have hz : y0=0 := by nlinarith [mul_pos hv (lt_of_le_of_ne hy0 (by intro hn; subst y0; linarith))]
    linarith
  have hx : 0<x0 := by
    by_contra! h
    have hz : x0=0 := le_antisymm h hx0
    subst x0; simp only [mul_zero, zero_add, zero_mul] at *
    have hc : 0<c := by linarith
    have h1 : y1=0 := by by_contra! hh; linarith [hc1t (lt_of_le_of_ne hy1 (Ne.symm hh))]
    have h2 : x1=0 := by by_contra! hh; linarith [hr1t (lt_of_le_of_ne hx1 (Ne.symm hh))]
    have h3 : y2=0 := by by_contra! hh; linarith [hc2t (lt_of_le_of_ne hy2 (Ne.symm hh))]
    linarith [hr2t (by linarith)]
  have hy : 0<y0 := by
    by_contra! hh
    have hz : y0=0 := le_antisymm hh hy0
    rw [hz] at hs; nlinarith [mul_pos hx hr]
  have hr' : r=v*y0 := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hr0 (Ne.symm hh)) hx,
      mul_le_mul_of_nonneg_left hc0 hy.le]
  have hc' : c=(1-v)*x0+x2 := by
    rw [hr'] at hs
    apply mul_left_cancel₀ hy.ne'; linarith
  have xx2 : 0<x2 := by nlinarith [mul_pos hv hx]
  have hy2r := hr2t xx2
  have hy2' : 0<y2 := by linarith
  have xx1c := hc2t hy2'
  have xx1 : 0<x1 := by linarith
  have hy1r := hr1t xx1
  have x0c := hc1t (by linarith)
  exact ⟨hx,hy,hr',hc',by linarith,by linarith,by linarith,by linarith⟩

end Patience.Bimatrix
