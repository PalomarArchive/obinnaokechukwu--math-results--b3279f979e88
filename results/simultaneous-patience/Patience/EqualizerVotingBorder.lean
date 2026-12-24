module
public import Patience.EqualizerVotingPair
public import Patience.EqualizerChainCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Binary unimodular borders produce integral voting certificates
Only the core must be unimodular over the integers. The bordered sign
matrix need not be unimodular; its nonzero determinant suffices. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
open Patience.Conversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
@[expose] public def zbit (b : Bool) : ℤ := if b then 1 else 0
@[expose] public def zsign (I : ι → Bool) : Option ι → ℤ
  | none => 1
  | some i => 1-2*zbit (I i)
@[expose] public def zborder (δ : ℤ) (I J : ι → Bool) (C : Matrix ι ι ℤ) :
    Matrix (Option ι) (Option ι) ℤ := Matrix.of fun i j =>
  -δ*zsign J i*(match i,j with | some a,some b => 1-2*C a b | _,_ => 1)*zsign I j
@[expose] public def zmass (δ : ℤ) (I : ι → Bool) (z : ι → ℤ) : Option ι → ℤ
  | none => δ*((∑ i,z i)-1)
  | some i => -δ*zsign I (some i)*z i

private theorem bit_cast (b : Bool) : ((zbit b : ℤ):ℝ)=bitEntry b := by cases b <;> norm_num [zbit,bitEntry]
omit [Fintype ι] [DecidableEq ι] in
private theorem sign_cast (I : ι → Bool) (i : Option ι) : (zsign I i : ℝ)=borderSign I i := by
  cases i <;> simp [zsign,borderSign,bit_cast]
omit [Fintype ι] [DecidableEq ι] in
public theorem zborder_cast (δ : ℤ) (I J : ι → Bool) (C : Matrix ι ι ℤ) :
    realMatrix (zborder δ I J C) = signedBorder 1 δ I J (realMatrix C) := by
  ext i j
  cases i <;> cases j <;> simp [realMatrix,zborder,signedBorder,rawBorder,sign_cast]
omit [DecidableEq ι] in
public theorem zmass_cast (δ : ℤ) (I : ι → Bool) (z : ι → ℤ) :
    realVector (zmass δ I z) = borderVector 1 δ I (realVector z) := by
  funext i; cases i <;> simp [zmass,realVector,borderVector,sign_cast]

private theorem real_unit {C : Matrix ι ι ℤ} (hc : IsUnit C) : IsUnit (realMatrix C) := by
  exact IsUnit.of_mul_eq_one (realMatrix C⁻¹) (by
    rw [← real_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hc),real_one])

/-- Two weighted rules from the actual binary border system, allowing the
two top spins and all ± signs. Positivity of the real formula is the only
arithmetic premise beyond the binary unimodular core. -/
public theorem binary_border_votes (C : Matrix ι ι ℤ) (hc : IsUnit C)
    (hg : IsPayoffGrid 1 (realMatrix C)) (δ : ℤ) (hd : δ*δ=1) (I J : ι → Bool) :
    let z := C⁻¹ *ᵥ (fun i => zbit (J i))
    let t := Cᵀ⁻¹ *ᵥ (fun i => zbit (I i))
    let Y := zmass δ I z
    let X := zmass δ J t
    (∀ i, 0 < borderVector 1 δ I (realVector z) i) →
    (∀ i, 0 < borderVector 1 δ J (realVector t) i) →
    Certified X ∧ Certified Y ∧ (∑ i,X i)=(∑ i,Y i) ∧ Odd (∑ i,Y i) := by
  intro z t Y X hy hx
  let D := zborder δ I J C
  have hC := real_unit hc
  have hd' : (δ:ℝ)*δ=1 := by exact_mod_cast hd
  have hD : IsUnit (realMatrix D) := zborder_cast δ I J C ▸
    isUnit_signedBorder 1 δ one_ne_zero (by intro he; simp [he] at hd') I J _ hC
  have hdet : D.det ≠ 0 := by
    have h := ((isUnit_iff_isUnit_det _).mp hD).ne_zero
    change (D.map (Int.castRingHom ℝ)).det ≠ 0 at h
    change ((Int.castRingHom ℝ).mapMatrix D).det ≠ 0 at h
    rw [← RingHom.map_det] at h
    intro hz; simp [hz] at h
  have hhg := signedBorder_grid 1 (δ : ℝ) hd' I J _ hg
  have hsg (i j : Option ι) : D i j=1 ∨ D i j= -1 := by
    obtain ⟨n,hn,he⟩ := hhg i j
    simp only [Nat.cast_one] at he
    rw [← zborder_cast] at he
    change ((1:ℝ)+(D i j:ℝ))/2=(n:ℝ) at he
    interval_cases n
    · right; exact_mod_cast (show (D i j :ℝ)= -1 by linarith)
    · left; exact_mod_cast (show (D i j :ℝ)=1 by linarith)
  have hsol (C : Matrix ι ι ℤ) (hU : IsUnit C) (I : ι → Bool) :
      realMatrix C *ᵥ realVector (C⁻¹ *ᵥ fun i => zbit (I i)) = fun i => bitEntry (I i) := by
    rw [← real_mulVec,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU),one_mulVec]
    funext i; exact bit_cast _
  have hx' : X ᵥ* D=1 := by
    have H := borderVector_mul_signedBorder 1 δ one_ne_zero hd' I J (realMatrix C) (realVector t)
      (hsol Cᵀ ((isUnit_transpose C).mpr hc) I)
    rw [← zborder_cast,← zmass_cast] at H
    rw [← mulVec_transpose,← real_transpose,← real_mulVec] at H
    rw [← mulVec_transpose]; funext i
    have he : ((((Dᵀ *ᵥ X) i):ℤ):ℝ)=1 := congrFun H i
    exact_mod_cast he
  have hy' : D *ᵥ Y=1 := by
    have H := signedBorder_mul_borderVector 1 δ one_ne_zero hd' I J (realMatrix C) (realVector z) (hsol C hc J)
    rw [← zborder_cast,← zmass_cast,← real_mulVec] at H
    funext i
    have he : ((((D *ᵥ Y) i):ℤ):ℝ)=1 := congrFun H i
    exact_mod_cast he
  rw [← zmass_cast] at hx hy
  change ∀ i, (0:ℝ) < (X i:ℝ) at hx
  change ∀ i, (0:ℝ) < (Y i:ℝ) at hy
  exact certified_pair D hsg hdet X Y (fun i => by exact_mod_cast hx i)
    (fun i => by exact_mod_cast hy i) hx' hy'

end Patience.Voting
