module
public import Patience.EqualizerChainEncode
public import Patience.DigitChainParameters
import Mathlib.Tactic.Positivity

/-! # Converting any unimodular grid inverse into a full equilibrium
This is the existence theorem of §5, at its stated order and with the
middle coordinates of each unnormalized strategy visible. No encoder,
sign margin, game, or equilibrium is an input. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
open Patience.DigitChain
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public abbrev Actions (ι : Type*) (h : ℕ) := Option (Index ι (Idx (2*(3*h)+1)))

omit [DecidableEq ι] in
public theorem card_actions (h : ℕ) : Fintype.card (Actions ι h) = Fintype.card ι+8*(6*h+1)+1 := by
  simp only [Actions,Index,Fintype.card_option,Fintype.card_sum,order_at_h0]
  omega

/-- The two denominators are literally the sums of the two displayed mass
vectors; each has a coordinate of normalized size 1/Λ, and every coordinate
is positive. The rank-one patience on both sides is consequently Λ. -/
public theorem inverse_to_game (q h : ℕ) (hq : 0 < q) (hsize : 128*Fintype.card ι ≤ 4^h)
    (A : Matrix ι ι ℤ) (hu : IsUnit A) (grid : IsPayoffGrid q (realMatrix A)) (a b : ι)
    (hmax : ∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) :
    let T := target (3*h)
    let B := realMatrix A⁻¹
    ∃ (v w : ι → ℤ) (i j : ι → Bool) (G : Matrix (Actions ι h) (Actions ι h) ℝ)
      (X Y : Actions ι h → ℝ) (Λ : ℝ),
      (∀ k, (if k=b then T else 0) ≤ v k ∧ v k ≤ (if k=b then T else 0)+16*(Fintype.card ι:ℤ)^2) ∧
      (∀ k, (if k=a then T else 0) ≤ w k ∧ w k ≤ (if k=a then T else 0)+16*(Fintype.card ι:ℤ)^2) ∧
      IsPayoffGrid q G ∧ |B a b| ≤ Λ ∧ (∀ k, 1 ≤ X k) ∧ (∀ k, 1 ≤ Y k) ∧
      (∀ x y u, SaddleAt G x y u ↔ x=normalizeMass X ∧ y=normalizeMass Y ∧ 2*u-q=Λ⁻¹) ∧
      ((∀ k, Λ⁻¹ ≤ normalizeMass X k) ∧ (∃ k, normalizeMass X k=Λ⁻¹)) ∧
      ((∀ k, Λ⁻¹ ≤ normalizeMass Y k) ∧ (∃ k, normalizeMass Y k=Λ⁻¹)) ∧
      (∀ k, X (some (.inr (.inl k)))=|(Bᵀ *ᵥ (realVector w-bitVec i)) k|) ∧
      (∀ k, Y (some (.inr (.inl k)))=|(B *ᵥ (realVector v-bitVec j)) k|) ∧
      Λ = ∑ k, X k ∧ Λ = ∑ k, Y k := by
  intro T B
  have : Nonempty ι := ⟨a⟩
  let L := 3*h
  let n := 2*L+1
  have hBu : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hu
  let c := fun k => if k=b then T else 0
  let d := fun k => if k=a then T else 0
  obtain ⟨v,w,hv,hw,s,t,hst⟩ := two_robust_integer_targets A⁻¹ hBu c d
  obtain ⟨hl,hcap,hdel,_,hsmall⟩ := source_parameters Fintype.card_pos hsize
  have hi : 16*(Fintype.card ι:ℤ)^2 < (digitWeight (2*h+1):ℤ) := by exact_mod_cast hcap
  obtain ⟨U,hU,heU,hP⟩ := realize_target hl a w hw hi hdel hsmall
  obtain ⟨V,hV,heV,hQ⟩ := realize_target hl b v hv hi hdel hsmall
  obtain ⟨hT,herr⟩ := source_error_budget Fintype.card_pos hsize
  have hsR := robust_real A⁻¹ b v s T hv herr (fun i j => (hst i j).1)
  have htR := robust_real (A⁻¹)ᵀ a w t T hw herr (fun i j => (hst i j).2)
  let M := |B a b|
  let δ : ℝ := if 0 ≤ B a b then 1 else -1
  have hd : |δ|=1 := by dsimp [δ]; split <;> norm_num
  have hab : δ*B a b=M := by
    dsimp [δ,M]; split
    · next hh => simp [abs_of_nonneg hh]
    · next hh => simp [abs_of_neg (lt_of_not_ge hh)]
  have hM : 1 ≤ M := by
    obtain ⟨j,hj⟩ : ∃ j, A⁻¹ a j ≠ 0 := by
      by_contra! he; exact ((isUnit_iff_isUnit_det _).mp hBu).ne_zero (det_eq_zero_of_row_eq_zero a he)
    change 1 ≤ |((A⁻¹ a b : ℤ):ℝ)|
    exact_mod_cast (Int.one_le_abs hj).trans (hmax a j)
  have hmaxR (i j : ι) : |B i j| ≤ M := by
    change |((A⁻¹ i j : ℤ):ℝ)| ≤ |((A⁻¹ a b : ℤ):ℝ)|
    exact_mod_cast hmax i j
  obtain ⟨hg,hg'⟩ := gamma_range L
  have hgR : (T : ℝ)/2 ≤ (gamma L : ℝ) := (div_le_iff₀ (by norm_num)).mpr (by
    rw [mul_comm]; exact_mod_cast hg)
  have AB : realMatrix A * B = 1 := by
    change realMatrix A * realMatrix A⁻¹ = _
    rw [← real_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),real_one]
  have BA : B * realMatrix A = 1 := by
    change realMatrix A⁻¹ * realMatrix A = _
    rw [← real_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),real_one]
  have SR : realMatrix (S n) * realMatrix (R n)=1 := by rw [← real_mul,S_mul_R,real_one]
  have RS : realMatrix (R n) * realMatrix (S n)=1 := by rw [← real_mul,R_mul_S,real_one]
  have H := game_of_encoder q hq (realMatrix (S n)) (realMatrix (R n)) (realMatrix U) (realMatrix V)
    (realMatrix A) B SR RS AB BA (binary_grid q hq _ S_binary) (binary_grid q hq _ hU)
    (binary_grid q hq _ hV) grid (mask n) (fun i => choiceSign (s i)) (fun i => choiceSign (t i))
    (scale n) a b T δ (gamma L) M hd hM hmaxR hab (by exact_mod_cast hT) hgR (by exact_mod_cast hg')
    (chain_control L) hP hQ
  have HH := H (heV ▸ hsR) (heU ▸ htR)
  dsimp only at HH
  rw [heV,heU] at HH
  obtain ⟨i,j,G,X,Y,Λ,hres⟩ := HH
  exact ⟨v,w,i,j,G,X,Y,Λ,hv,hw,hres⟩

end Patience.Conversion
