module
public import Patience.EqualizerBimatrixSystem
import Mathlib.Tactic.FieldSimp

/-! # Both directions of the bimatrix equilibrium formula
The necessity statement quantifies over arbitrary mixed Nash equilibria.
No positivity assumption is imposed on a candidate equilibrium. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι : Type*} [Fintype ι]

@[expose] public noncomputable def extendStrat (p : ι → ℝ) (a b d : ℝ) : Act ι → ℝ :=
  Sum.elim (fun i => p i/d) (fun c => if c then b/d else a/d)
@[expose] public noncomputable def rowStrat (p : ι → ℝ) (v : ℝ) := extendStrat p 1 v (2+v)
@[expose] public noncomputable def colStrat (p : ι → ℝ) (v : ℝ) := extendStrat p v v (1+2*v)

private theorem extended_mass (p : ι → ℝ) (hp : IsMixed p) (a b d : ℝ) :
    mass (extendStrat p a b d)=1/d := by simp [mass,main,extendStrat,div_eq_mul_inv,← Finset.sum_mul,hp.2]

private theorem extended_mixed (p : ι → ℝ) (hp : IsMixed p) (a b d : ℝ) (ha : 0≤a)
    (hb : 0≤b) (hd : 0<d) (he : d=1+a+b) : IsMixed (extendStrat p a b d) := by
  constructor
  · rintro (i|c)
    · exact div_nonneg (hp.1 i) hd.le
    · cases c <;> exact div_nonneg (by assumption) hd.le
  · simp [Fintype.sum_sum_type,extendStrat,div_eq_mul_inv,← Finset.sum_mul,hp.2]
    field_simp; linarith

public theorem core_tight {G : Matrix ι ι ℝ} {p z : ι → ℝ} {v : ℝ}
    (h : SaddleAt G p z v) :
    (∀ i, 0<p i → (G *ᵥ z) i =v) ∧ (∀ j, 0<z j → (p ᵥ* G) j=v) := by
  have hr := h.2.2.1
  have hc := h.2.2.2
  have upto : p ⬝ᵥ (G *ᵥ z) ≤ v := by
    calc _ ≤ ∑ i,p i*v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (h.1.1 i)
         _ = _ := by rw [← Finset.sum_mul,h.1.2,one_mul]
  have down : v ≤ (p ᵥ* G) ⬝ᵥ z := by
    calc v = ∑ j,v*z j := by rw [← Finset.mul_sum,h.2.1.2,mul_one]
         _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (h.2.1.1 j)
  have he : p ⬝ᵥ (G *ᵥ z)=v := le_antisymm upto (by rwa [dotProduct_mulVec])
  have he' : (p ᵥ* G) ⬝ᵥ z=v := (dotProduct_mulVec ..).symm.trans he
  constructor
  · intro i hi
    apply le_antisymm (hc i)
    by_contra! hn
    have hh : p ⬝ᵥ (G *ᵥ z) < ∑ j,p j*v := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hc j) (h.1.1 j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hn hi⟩
    rw [he,← Finset.sum_mul,h.1.2,one_mul] at hh; exact hh.false
  · intro i hi
    apply le_antisymm _ (hr i)
    by_contra! hn
    have hh : (∑ j,v*z j) < (p ᵥ* G) ⬝ᵥ z := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (hr j) (h.2.1.1 j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right hn hi⟩
    rw [he',← Finset.mul_sum,h.2.1.2,mul_one] at hh; exact hh.false

omit [Fintype ι] in
private theorem main_extended (p : ι → ℝ) (a b d : ℝ) :
    main (extendStrat p a b d)=d⁻¹ • p := by funext i; change p i/d = d⁻¹*p i; rw [inv_mul_eq_div]

/-- Construction needs only a core saddle with interior value. -/
public theorem extended_nash (G : Matrix ι ι ℝ) {x y : ι → ℝ} {v : ℝ} (h : SaddleAt G x y v)
    (hv : 0<v) :
    Nash (rowPay G) (colPay G) (rowStrat x v) (colStrat y v) := by
  let d := 2+v
  let e := 1+2*v
  have hd : 0<d := by dsimp [d]; linarith
  have he : 0<e := by dsimp [e]; linarith
  have hx := extended_mixed x h.1 1 v d zero_le_one hv.le hd (by dsimp [d]; ring)
  have hy := extended_mixed y h.2.1 v v e hv.le hv.le he (by dsimp [e]; ring)
  let X := rowStrat x v
  let Y := colStrat y v
  have rr (i : ι) : (rowPay G *ᵥ Y) (.inl i)=(G *ᵥ y) i/e := by
    rw [(pay_rows G Y).1]; dsimp only [Y,colStrat]; rw [main_extended,mulVec_smul]
    change e⁻¹ * (G *ᵥ y) i = _; rw [inv_mul_eq_div]
  have cc (j : ι) : (X ᵥ* colPay G) (.inl j)=(1-(x ᵥ* G) j+v)/d := by
    rw [(pay_cols G X).1]; dsimp only [X,rowStrat]; rw [extended_mass _ h.1,main_extended,smul_vecMul]
    change 1/d-d⁻¹*(x ᵥ* G) j+v/d=_
    rw [inv_mul_eq_div]; ring
  obtain ⟨rt,ct⟩ := core_tight h
  refine ⟨hx,hy,v/e,1/d,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro (i|b)
    · rw [rr]; exact div_le_div_of_nonneg_right (h.2.2.2 i) he.le
    · rw [(pay_rows G Y).2]; cases b <;> exact le_rfl
  · rintro (i|b) hi
    · rw [rr,rt i ((div_pos_iff_of_pos_right hd).mp hi)]
    · rw [(pay_rows G Y).2]; cases b <;> rfl
  · rintro (j|b)
    · rw [cc]; apply div_le_div_of_nonneg_right _ hd.le; linarith [h.2.2.1 j]
    · cases b with
      | false => rw [(pay_cols G X).2.1]; exact (extended_mass _ h.1 ..).le
      | true => rw [(pay_cols G X).2.2]; exact le_rfl
  · rintro (j|b) hj
    · rw [cc,ct j ((div_pos_iff_of_pos_right he).mp hj)]; ring
    · cases b with
      | false => rw [(pay_cols G X).2.1]; exact extended_mass _ h.1 ..
      | true => exact (pay_cols G X).2.2

end Patience.Bimatrix
