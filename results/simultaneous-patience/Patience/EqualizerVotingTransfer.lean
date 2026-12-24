module
public import Patience.EqualizerVotingBorder
public import Patience.EqualizerBimatrixEquilibrium
/-! # Transfer the actual game denominator to a minimum voting total -/
open Matrix
open scoped BigOperators Matrix
namespace Patience.Voting
open Patience.Conversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A binary integral border game with bias 1/L and a full saddle produces
two actual uniquely minimizing majority weight vectors, each of total L. -/
public theorem votes_of_game (C : Matrix ι ι ℤ) (hc : IsUnit C)
    (hg : IsPayoffGrid 1 (realMatrix C)) (δ : ℤ) (hd : δ*δ=1) (I J : ι → Bool)
    (x y : Option ι → ℝ) (v L : ℝ) (hL : 0<L) (hb : 2*v-1=L⁻¹)
    (hx : ∀ i, 0<x i) (hy : ∀ i, 0<y i)
    (hs : SaddleAt (shiftPayoff 1 (signedBorder 1 δ I J (realMatrix C))) x y v) :
    ∃ X Y : Option ι → ℤ, Certified X ∧ Certified Y ∧
      ((∑ i,X i):ℝ)=L ∧ ((∑ i,Y i):ℝ)=L ∧
      realVector X=L • x ∧ realVector Y=L • y := by
  let D := signedBorder 1 (δ:ℝ) I J (realMatrix C)
  let z := C⁻¹ *ᵥ fun i => zbit (J i)
  let t := Cᵀ⁻¹ *ᵥ fun i => zbit (I i)
  let X := zmass δ J t
  let Y := zmass δ I z
  have hU : IsUnit (realMatrix C) := IsUnit.of_mul_eq_one (realMatrix C⁻¹) (by
    rw [← real_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hc),real_one])
  have hd' : (δ:ℝ)*δ=1 := by exact_mod_cast hd
  have hu : IsUnit D := isUnit_signedBorder 1 δ one_ne_zero (by intro e; simp [e] at hd') I J _ hU
  have solve (B : Matrix ι ι ℤ) (hB : IsUnit B) (J : ι → Bool) :
      realMatrix B *ᵥ realVector (B⁻¹ *ᵥ fun i => zbit (J i))=fun i => bitEntry (J i) := by
    rw [← real_mulVec,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB),one_mulVec]
    funext i; cases hh : J i <;> norm_num [realVector,zbit,bitEntry,hh]
  have xd : realVector X ᵥ* D = 1 := by
    rw [show realVector X = _ from zmass_cast δ J t]
    exact borderVector_mul_signedBorder 1 δ one_ne_zero hd' I J _ _ (solve Cᵀ ((isUnit_transpose _).mpr hc) I)
  have yd : D *ᵥ realVector Y = 1 := by
    rw [show realVector Y = _ from zmass_cast δ I z]
    exact signedBorder_mul_borderVector 1 δ one_ne_zero hd' I J _ _ (solve C hc J)
  obtain ⟨rt,ct⟩ := Bimatrix.core_tight hs
  have xe : realVector X=L • x := by
    apply vecMul_injective_iff_isUnit.mpr hu
    change realVector X ᵥ* D = (L • x) ᵥ* D
    rw [xd,smul_vecMul]
    funext i
    have hh := ct i (hy i)
    change (x ᵥ* shiftPayoff 1 D) i=v at hh
    rw [vecMul_shiftPayoff 1 D x hs.1] at hh
    have hh' : (x ᵥ* D) i = L⁻¹ := by linarith
    change 1=L*(x ᵥ* D) i; rw [hh',mul_inv_cancel₀ hL.ne']
  have ye : realVector Y=L • y := by
    apply mulVec_injective_iff_isUnit.mpr hu
    rw [yd,mulVec_smul]
    funext i
    have hh := rt i (hx i)
    change (shiftPayoff 1 D *ᵥ y) i=v at hh
    rw [shiftPayoff_mulVec 1 D y hs.2.1] at hh
    have hh' : (D *ᵥ y) i=L⁻¹ := by linarith
    change 1=L*(D *ᵥ y) i; rw [hh',mul_inv_cancel₀ hL.ne']
  have posX : ∀ i, 0 < borderVector 1 δ J (realVector t) i := by
    rw [← zmass_cast]; change ∀ i,0<realVector X i; rw [xe]; exact fun i => mul_pos hL (hx i)
  have posY : ∀ i, 0 < borderVector 1 δ I (realVector z) i := by
    rw [← zmass_cast]; change ∀ i,0<realVector Y i; rw [ye]; exact fun i => mul_pos hL (hy i)
  obtain ⟨xc,yc,_⟩ := binary_border_votes C hc hg δ hd I J posY posX
  refine ⟨X,Y,xc,yc,?_,?_,xe,ye⟩
  · change (∑ i,realVector X i)=_; rw [xe]; simp [← Finset.mul_sum,hs.1.2]
  · change (∑ i,realVector Y i)=_; rw [ye]; simp [← Finset.mul_sum,hs.2.1.2]

end Patience.Voting
