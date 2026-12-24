module
public import Patience.EqualizerConversionCert
import Mathlib.Tactic.Linarith

/-! # Two-sided conversion of an encoder frame to a grid game
Both players' signed vectors are checked against the same payoff matrix.
The transposed solve uses the actual reverse permutation of the outer
coordinate groups rather than assuming a second separate game. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
namespace Conversion
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

public abbrev Index (ι κ : Type*) := κ ⊕ (ι ⊕ κ)

@[expose] public def reverse : Index ι κ → Index ι κ
  | .inl t => .inr (.inr t)
  | .inr (.inl t) => .inr (.inl t)
  | .inr (.inr t) => .inl t

private theorem sum_reverse (f : Index ι κ → ℝ) : (∑ i, f (reverse i))=∑ i, f i := by
  simp only [Fintype.sum_sum_type,reverse]; ring

private theorem border_reverse (q δ : ℝ) (I : Index ι κ → Bool) (t : Index ι κ → ℝ) :
    borderVector q δ (I ∘ reverse) (t ∘ reverse) =
      (borderVector q δ I t) ∘ Option.map reverse := by
  funext i; cases i with
  | none =>
    change δ*((∑ i, t (reverse i))-1/q) = δ*((∑ i,t i)-1/q)
    rw [sum_reverse]
  | some i => rfl

omit [Fintype κ] [Fintype ι] in
public theorem core_grid (q : ℕ) (S : Matrix κ κ ℝ) (U V : Matrix κ ι ℝ)
    (A : Matrix ι ι ℝ) (hS : IsPayoffGrid q S) (hU : IsPayoffGrid q U)
    (hV : IsPayoffGrid q V) (hA : IsPayoffGrid q A) : IsPayoffGrid q (conversionCore S U V A) := by
  intro i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · exact hS i j
  · exact hU i j
  · exact ⟨0,Nat.zero_le q,by simp [conversionCore]⟩
  · exact ⟨0,Nat.zero_le q,by simp [conversionCore]⟩
  · exact hA i j
  · exact hV j i
  · exact ⟨0,Nat.zero_le q,by simp [conversionCore]⟩
  · exact ⟨0,Nat.zero_le q,by simp [conversionCore]⟩
  · exact hS j i

variable [DecidableEq κ] [DecidableEq ι]
/-- Two-sided composition at an explicitly bounded encoder frame. The
unimodular inverse, encoder matrices, two targets and row sign certificates
are inputs; the two circular-looking middle selectors are then constructed,
not assumed. The proof gives the exact absolute middle coordinates. -/
public theorem game_of_encoder (q : ℕ) (hq : 0 < q) (S R : Matrix κ κ ℝ)
    (U V : Matrix κ ι ℝ) (A B : Matrix ι ι ℝ)
    (hSR : S*R=1) (hRS : R*S=1) (hAB : A*B=1) (hBA : B*A=1)
    (gs : IsPayoffGrid q S) (gu : IsPayoffGrid q U) (gv : IsPayoffGrid q V) (ga : IsPayoffGrid q A)
    (η : κ → Bool) (s t : ι → ℝ) (r : κ → ℝ) (a b : ι) (T δ γ M : ℝ)
    (hδ : |δ|=1) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hab : δ*B a b=M)
    (hT : 64 ≤ T) (hγ : T/2 ≤ γ) (hγ' : γ ≤ T)
    (hR : ChainControl R η r T) (hP : EncodedSpike (R*U) a r T γ)
    (hQ : EncodedSpike (R*V) b r T γ)
    (hv : RobustTarget B b ((R*V)ᵀ *ᵥ bitVec η) s T)
    (hw : RobustTarget Bᵀ a ((R*U)ᵀ *ᵥ bitVec η) t T) :
    let w := (R*U)ᵀ *ᵥ bitVec η
    let v := (R*V)ᵀ *ᵥ bitVec η
    ∃ (i j : ι → Bool) (G : Matrix (Option (Index ι κ)) (Option (Index ι κ)) ℝ)
      (X Y : Option (Index ι κ) → ℝ) (Λ : ℝ),
      IsPayoffGrid q G ∧ M ≤ Λ ∧ (∀ k, 1 ≤ X k) ∧ (∀ k, 1 ≤ Y k) ∧
      (∀ x y u, SaddleAt G x y u ↔ x=normalizeMass X ∧ y=normalizeMass Y ∧ 2*u-q=Λ⁻¹) ∧
      ((∀ k, Λ⁻¹ ≤ normalizeMass X k) ∧ (∃ k, normalizeMass X k=Λ⁻¹)) ∧
      ((∀ k, Λ⁻¹ ≤ normalizeMass Y k) ∧ (∃ k, normalizeMass Y k=Λ⁻¹)) ∧
      (∀ k, X (some (.inr (.inl k)))=|(Bᵀ *ᵥ (w-bitVec i)) k|) ∧
      (∀ k, Y (some (.inr (.inl k)))=|(B *ᵥ (v-bitVec j)) k|) ∧
      Λ = ∑ k, X k ∧ Λ = ∑ k, Y k := by
  intro w v
  let f := Rᵀ *ᵥ bitVec η
  let θ := fun l => positiveBit (δ*f l)
  let i := fun l => positiveBit (-δ*s l)
  let j := fun l => positiveBit (-δ*t l)
  let e := R *ᵥ bitVec θ
  let I := conversionBits δ η s f
  let J := conversionBits δ η t f ∘ reverse
  let z := conversionSide (R*U) B (v-bitVec j) e f
  let t' := conversionSide (R*V) Bᵀ (w-bitVec i) e f
  let C := conversionCore S U V A
  let X := borderVector q δ J (t' ∘ reverse)
  let Y := borderVector q δ I z
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hd : δ*δ=1 := by rw [← sq,← sq_abs,hδ]; norm_num
  have hz : C *ᵥ z = bitVec J := by
    convert! conversionCore_solve S R U V A B hSR hRS hAB (bitVec θ) (bitVec η) (bitVec j) using 1
    funext k; rcases k with k|(k|k) <;> rfl
  have ht : Cᵀ *ᵥ (t' ∘ reverse) = bitVec I := by
    have he : t' ∘ reverse = joinThree f (-(Bᵀ *ᵥ (w-bitVec i))) ((R*V) *ᵥ (Bᵀ *ᵥ (w-bitVec i))+e) := by
      funext k; rcases k with k|(k|k) <;> rfl
    rw [he]
    convert! conversionCore_solve_transpose S R U V A B hSR hRS hBA (bitVec η) (bitVec θ) (bitVec i) using 1
    funext k; rcases k with k|(k|k) <;> rfl
  have hu : IsUnit C := conversionCore_isUnit S U V A
    (show IsUnit S from ⟨⟨S,R,hSR,hRS⟩,rfl⟩) (show IsUnit A from ⟨⟨A,B,hAB,hBA⟩,rfl⟩)
  have hz' : C⁻¹ *ᵥ bitVec J = z := by rw [← hz,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),one_mulVec]
  have ht' : Cᵀ⁻¹ *ᵥ bitVec I = t' ∘ reverse := by
    rw [← ht,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose _).mpr hu)),one_mulVec]
  have hy := conversion_forward_ready R (R*U) B η θ j s v r a b T δ γ M q hδ hM hB hab hT hγ hγ' hqr hR hP hv
  have hx := conversion_forward_ready R (R*V) Bᵀ η θ i t w r b a T δ γ M q hδ hM
    (fun i j => hB j i) hab hT hγ hγ' hqr hR hQ hw
  have hX : X = borderVector q δ (conversionBits δ η t f) t' ∘ Option.map reverse :=
    border_reverse q δ _ _
  have xx : (∀ k, 1 ≤ X k) ∧ (∃ k, X k=1) := by
    refine ⟨fun k => hX ▸ hx.1 _,?_⟩
    obtain ⟨k,hk⟩ := hx.2.1
    refine ⟨k.map reverse,?_⟩
    rw [hX]; cases k with
    | none => exact hk
    | some k => rcases k with k|(k|k) <;> exact hk
  have hh := border_equilibrium q hq δ hd I J C hu (core_grid q S U V A gs gu gv ga)
  dsimp only at hh
  change _ → _ → _ → _ → _ at hh
  unfold bitVec at hz' ht'
  rw [hz',ht'] at hh
  obtain ⟨g,heq,hs,hm,hn⟩ := hh xx.1 xx.2 hy.1 hy.2.1
  have hsum : M ≤ ∑ k, X k := by
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ) (f := X)
      (fun k _ => zero_le_one.trans (xx.1 k)) (Finset.mem_univ none))
    rw [hX]; exact hx.2.2.1
  exact ⟨i,j,_,X,Y,_,g,hsum,xx.1,hy.1,hs,hm,hn,
    fun k => by rw [hX]; exact hx.2.2.2 k,hy.2.2.2,rfl,heq⟩

end Conversion
end Patience
