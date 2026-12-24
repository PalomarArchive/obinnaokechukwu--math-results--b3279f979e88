module
public import Patience.EqualizerVotingBorder
public import Patience.EqualizerConversionExplicit
/-! # Recover the integral certificates of the two-sided conversion frame -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
open Conversion
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem cast_core (S : Matrix κ κ ℤ) (U V : Matrix κ ι ℤ) (A : Matrix ι ι ℤ) :
    realMatrix (conversionCore S U V A)=conversionCore (realMatrix S) (realMatrix U) (realMatrix V) (realMatrix A) := by
  ext i j; rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> simp [conversionCore,realMatrix]

omit [Fintype ι] [DecidableEq ι] in
private theorem cast_solution (C : Matrix κ κ ℤ) (hC : IsUnit C) (J : κ → Bool)
    (z : κ → ℝ) (hz : realMatrix C *ᵥ z=bitVec J) :
    realVector (C⁻¹ *ᵥ fun i => zbit (J i))=z := by
  have hu := (isUnit_iff_isUnit_det _).mp hC
  have he : realVector (fun i=>zbit (J i))=bitVec J := by
    funext i; cases h : J i <;> simp [realVector,zbit,bitVec,bitEntry,h]
  rw [real_mulVec,he,←hz,mulVec_mulVec,←real_mul,nonsing_inv_mul _ hu,real_one,one_mulVec]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem reverse_border (δ : ℝ) (I : Index ι κ → Bool) (t : Index ι κ → ℝ) :
    borderVector 1 δ (I ∘ reverse) (t ∘ reverse) = (borderVector 1 δ I t) ∘ Option.map reverse := by
  funext i; cases i with
  | some i => rfl
  | none =>
    change δ*((∑ i,t (reverse i))-1/1)=δ*((∑ i,t i)-1/1)
    simp only [Fintype.sum_sum_type,reverse]; ring

/-- Both rules use the actual integral solves. In particular integrality and
unique integer minimality do not follow merely from positive real optimum vectors. -/
public theorem encoder_votes (S R : Matrix κ κ ℤ) (U V : Matrix κ ι ℤ)
    (A : Matrix ι ι ℤ) (B : Matrix ι ι ℝ) (hSR : S*R=1) (hRS : R*S=1) (hA : IsUnit A)
    (hAB : realMatrix A*B=1) (hBA : B*realMatrix A=1)
    (gs : IsPayoffGrid 1 (realMatrix S)) (gu : IsPayoffGrid 1 (realMatrix U))
    (gv : IsPayoffGrid 1 (realMatrix V)) (ga : IsPayoffGrid 1 (realMatrix A))
    (η : κ → Bool) (s t : ι → ℝ) (r : κ → ℝ) (a b : ι) (T : ℝ) (δ : ℤ) (γ M : ℝ)
    (hd : δ*δ=1) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hab : δ*B a b=M)
    (hT : 64 ≤ T) (hγ : T/2 ≤ γ) (hγ' : γ ≤ T)
    (hR : ChainControl (realMatrix R) η r T)
    (hP : EncodedSpike (realMatrix R*realMatrix U) a r T γ) (hQ : EncodedSpike (realMatrix R*realMatrix V) b r T γ)
    (hv : RobustTarget B b ((realMatrix R*realMatrix V)ᵀ *ᵥ bitVec η) s T)
    (hw : RobustTarget Bᵀ a ((realMatrix R*realMatrix U)ᵀ *ᵥ bitVec η) t T) :
    ∃ X Y : Option (Index ι κ) → ℤ, Certified X ∧ Certified Y ∧
      (∑ i,X i)=(∑ i,Y i) ∧ Odd (∑ i,Y i) ∧ M ≤ ((∑ i,Y i):ℝ) := by
  let F := realMatrix R
  let P := F*realMatrix U
  let Q := F*realMatrix V
  let v := Qᵀ *ᵥ bitVec η
  let w := Pᵀ *ᵥ bitVec η
  let f := Fᵀ *ᵥ bitVec η
  let θ := fun l => positiveBit ((δ:ℝ)*f l)
  let i := fun l => positiveBit (-(δ:ℝ)*s l)
  let j := fun l => positiveBit (-(δ:ℝ)*t l)
  let e := F *ᵥ bitVec θ
  let I := conversionBits δ η s f
  let J' := conversionBits δ η t f
  let J := J' ∘ reverse (ι:=ι)
  let z := conversionSide P B (v-bitVec j) e f
  let t' := conversionSide Q Bᵀ (w-bitVec i) e f
  let C := conversionCore S U V A
  have hS : IsUnit S := ⟨⟨S,R,hSR,hRS⟩,rfl⟩
  have hC : IsUnit C := conversionCore_isUnit S U V A hS hA
  have sd : |(δ:ℝ)|=1 := by rcases mul_self_eq_one_iff.mp hd with he|he <;> simp [he]
  have sr : realMatrix S*F=1 := by rw [←real_mul,hSR,real_one]
  have rs : F*realMatrix S=1 := by rw [←real_mul,hRS,real_one]
  have grid : IsPayoffGrid 1 (realMatrix C) := (cast_core S U V A) ▸ core_grid 1 _ _ _ _ gs gu gv ga
  have hz : realMatrix C *ᵥ z=bitVec J := by
    rw [show realMatrix C=_ from cast_core S U V A]
    convert! conversionCore_solve (realMatrix S) F (realMatrix U) (realMatrix V) (realMatrix A) B sr rs hAB (bitVec θ) (bitVec η) (bitVec j) using 1
    funext k; rcases k with k|(k|k) <;> rfl
  have ht : realMatrix Cᵀ *ᵥ (t' ∘ reverse)=bitVec I := by
    rw [real_transpose,show realMatrix C=_ from cast_core S U V A]
    have he : t' ∘ reverse = joinThree f (-(Bᵀ *ᵥ (w-bitVec i))) (Q *ᵥ (Bᵀ *ᵥ (w-bitVec i))+e) := by
      funext k; rcases k with k|(k|k) <;> rfl
    rw [he]
    convert! conversionCore_solve_transpose (realMatrix S) F (realMatrix U) (realMatrix V) (realMatrix A) B sr rs hBA (bitVec η) (bitVec θ) (bitVec i) using 1
    funext k; rcases k with k|(k|k) <;> rfl
  have hy := conversion_forward_ready F P B η θ j s v r a b T δ γ M 1 sd hM hB hab hT hγ hγ' le_rfl hR hP hv
  have hx := conversion_forward_ready F Q Bᵀ η θ i t w r b a T δ γ M 1 sd hM (fun i j=>hB j i) hab hT hγ hγ' le_rfl hR hQ hw
  let Z := C⁻¹ *ᵥ fun i => zbit (J i)
  let W := Cᵀ⁻¹ *ᵥ fun j => zbit (I j)
  have heZ : realVector Z=z := cast_solution C hC J z hz
  have heW : realVector W=t' ∘ reverse := cast_solution Cᵀ ((isUnit_transpose _).mpr hC) I _ ht
  have VY (k) : 0<borderVector 1 δ I (realVector Z) k := heZ ▸ zero_lt_one.trans_le (hy.1 k)
  have VX (k) : 0<borderVector 1 δ J (realVector W) k := by
    rw [heW,show J=J' ∘ reverse from rfl,reverse_border]
    exact zero_lt_one.trans_le (hx.1 _)
  obtain ⟨cX,cY,sum,odd⟩ := binary_border_votes C hC grid δ hd I J VY VX
  have H : (realVector (zmass δ I Z))=borderVector 1 δ I z := (zmass_cast δ I Z).trans (congrArg _ heZ)
  refine ⟨_,_,cX,cY,sum,odd,?_⟩
  change M ≤ ∑ k,realVector (zmass δ I Z) k
  rw [H]
  exact hy.2.2.1.trans (Finset.single_le_sum (s:=Finset.univ) (fun k _=>zero_le_one.trans (hy.1 k)) (Finset.mem_univ none))
end Patience.Voting
