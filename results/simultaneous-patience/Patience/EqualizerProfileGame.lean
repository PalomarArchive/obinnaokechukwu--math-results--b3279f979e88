module
public import Patience.EqualizerRankPad
import Mathlib.Tactic.Positivity

/-! # One conversion game at all ranks
The game is fixed before choosing the rank, the number of controlled
coordinates, or the scale bounding their inverse rows and columns. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public noncomputable def bandFactor (m h : ℕ) : ℝ :=
  m*((DigitChain.target (3*h):ℝ)+16*(m:ℝ)^2+1)

omit [DecidableEq ι] in
private theorem bounded_action (B : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) (C K : ℝ)
    (hc : 0 ≤ C) (hr : ∀ j, |B i j| ≤ C) (hv : ∀ j, |v j| ≤ K) :
    |(B *ᵥ v) i| ≤ C * ((Fintype.card ι : ℝ)*K) := by
  calc
    |∑ j, B i j*v j| ≤ ∑ j, |B i j*v j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, C*K := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hr j) (hv j) (abs_nonneg _) hc
    _ = _ := by simp; ring

private theorem perturbed_bounded (b : ι) (T : ℤ) (hT : 0 ≤ T) (v : ι → ℤ)
    (hv : ∀ i, (if i=b then T else 0) ≤ v i ∧ v i ≤ (if i=b then T else 0)+16*(Fintype.card ι:ℤ)^2)
    (j : ι → Bool) (i : ι) :
    |(realVector v-bitVec j) i| ≤ (T:ℝ)+16*(Fintype.card ι : ℝ)^2+1 := by
  have hi (i : ι) : 0 ≤ v i ∧ v i ≤ T+16*(Fintype.card ι:ℤ)^2 := by
    obtain ⟨ll,uu⟩ := hv i
    by_cases hh : i=b <;> simp [hh] at ll uu ⊢ <;> constructor <;> linarith
  have h0 : (0:ℝ) ≤ v i := by exact_mod_cast (hi i).1
  have h1 : (v i:ℝ) ≤ T+16*(Fintype.card ι:ℝ)^2 := by exact_mod_cast (hi i).2
  have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
  change |(v i : ℝ)-bitEntry (j i)| ≤ _
  cases hj : j i <;> simp [bitEntry] <;> apply abs_le.mpr <;> constructor <;>
    linarith [sq_nonneg (Fintype.card ι : ℝ)]

public theorem inverse_to_profile (q h : ℕ) (hq : 0 < q) (hsize : 128*Fintype.card ι ≤ 4^h)
    (A : Matrix ι ι ℤ) (hu : IsUnit A) (hg : IsPayoffGrid q (realMatrix A)) (a b : ι)
    (hmax : ∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) :
    ∃ G : Matrix (Actions ι h) (Actions ι h) ℝ, IsPayoffGrid q G ∧ UniqueFull G ∧
      ∀ k : ℕ, ∀ C : ℝ, 0 ≤ C → ∀ E F : Fin (k+1) ↪ ι,
      (∀ t j, |(realMatrix A⁻¹) (E t) j| ≤ C) →
      (∀ t i, |(realMatrix A⁻¹) i (F t)| ≤ C) →
      |(realMatrix A⁻¹) a b| / (C*bandFactor (Fintype.card ι) h) ≤ gameRankCost G (k+1) := by
  obtain ⟨v,w,i,j,G,X,Y,L,hv,hw,hgG,hM,hX,hY,hs,_,_,hxc,hyc,hLX,hLY⟩ :=
    inverse_to_game q h hq hsize A hu hg a b hmax
  let x := normalizeMass X
  let y := normalizeMass Y
  let t : ℝ := (q+L⁻¹)/2
  have ht : 2*t-q=L⁻¹ := by dsimp [t]; ring
  have hLp : 0 < L := hLX ▸ Finset.sum_pos (fun i _ => zero_lt_one.trans_le (hX i)) Finset.univ_nonempty
  have hxpos := normalizeMass_pos X (fun i => zero_lt_one.trans_le (hX i))
  have hypos := normalizeMass_pos Y (fun i => zero_lt_one.trans_le (hY i))
  have hxy := (hs x y t).mpr ⟨rfl,rfl,ht⟩
  have huniq (z a u) (he : SaddleAt G z a u) : z=x ∧ a=y ∧ u=t :=
    let hh := (hs z a u).mp he; ⟨hh.1,hh.2.1,by linarith [hh.2.2]⟩
  refine ⟨G,hgG,⟨x,y,t,hxy,hxpos,hypos,huniq⟩,?_⟩
  intro k C hC E F hrow hcol
  let T := DigitChain.target (3*h)
  let K := (T:ℝ)+16*(Fintype.card ι : ℝ)^2+1
  have hT : 0 ≤ T := (by decide : (0:ℤ)≤4).trans (DigitChain.target_pos _)
  have hk : 0 ≤ K := by
    dsimp [K]
    have hh : 0 ≤ (T:ℝ) := by exact_mod_cast hT
    linarith [sq_nonneg (Fintype.card ι : ℝ)]
  let emb (e : Fin (k+1) ↪ ι) : Fin (k+1) ↪ Actions ι h :=
    ⟨fun c => some (.inr (.inl (e c))),fun _ _ he => e.injective (Sum.inl_injective (Sum.inr_injective (Option.some.inj he)))⟩
  have hxe (c : Fin (k+1)) : x (emb F c) ≤ (C*bandFactor (Fintype.card ι) h)/L := by
    have hh := bounded_action (realMatrix A⁻¹)ᵀ _ (F c) C K hC (hcol c) (perturbed_bounded a T hT w hw i)
    change (∑ l,X l)⁻¹*X (some (.inr (.inl (F c)))) ≤ _
    rw [← hLX,hxc,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hh hLp.le
  have hye (c : Fin (k+1)) : y (emb E c) ≤ (C*bandFactor (Fintype.card ι) h)/L := by
    have hh := bounded_action (realMatrix A⁻¹) _ (E c) C K hC (hrow c) (perturbed_bounded b T hT v hv j)
    change (∑ l,Y l)⁻¹*Y (some (.inr (.inl (E c)))) ≤ _
    rw [← hLY,hyc,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hh hLp.le
  have hden : 0 ≤ C*bandFactor (Fintype.card ι) h :=
    mul_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hk)
  rw [gameRankCost_unique x y t hxy (fun z a u he => let hh := huniq z a u he; ⟨hh.1,hh.2.1⟩)]
  exact (div_le_div_of_nonneg_right hM hden).trans (le_min (cost_lower_of_slots x _ hxpos hxe)
    (cost_lower_of_slots y _ hypos hye))

end Patience.Conversion
