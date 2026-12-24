module
public import Patience.EqualizerVotingFrame
/-! # Voting weights from a concrete unimodular binary inverse -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
open Conversion DigitChain
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No frame, feasible vote, or rank of an equilibrium is an input. Both
integer representations are synthesized from the bounded unimodular core. -/
public theorem inverse_to_votes (h : ℕ) (hsize : 128*Fintype.card ι ≤ 4^h)
    (A : Matrix ι ι ℤ) (hu : IsUnit A) (grid : IsPayoffGrid 1 (realMatrix A)) (a b : ι)
    (hmax : ∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) :
    ∃ X Y : Actions ι h → ℤ, Certified X ∧ Certified Y ∧
      (∑ i,X i)=(∑ i,Y i) ∧ Odd (∑ i,Y i) ∧ |(realMatrix A⁻¹) a b|≤((∑ i,Y i):ℝ) := by
  let T := target (3*h)
  let B := realMatrix A⁻¹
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
  let δ : ℤ := if 0 ≤ B a b then 1 else -1
  have hd : δ*δ=1 := by dsimp [δ]; split <;> norm_num
  have hab : (δ:ℝ)*B a b=M := by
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
  exact encoder_votes (S n) (R n) U V A B (S_mul_R _) (R_mul_S _) hu AB BA
    (binary_grid 1 (by decide) _ S_binary) (binary_grid 1 (by decide) _ hU)
    (binary_grid 1 (by decide) _ hV) grid (mask n) (fun i=>choiceSign (s i)) (fun i=>choiceSign (t i))
    (scale n) a b T δ (gamma L) M hd hM hmaxR hab (by exact_mod_cast hT) hgR (by exact_mod_cast hg')
    (chain_control L) hP hQ (heV ▸ hsR) (heU ▸ htR)

end Patience.Voting
