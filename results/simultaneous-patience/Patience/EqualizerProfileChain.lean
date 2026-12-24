module
public import Patience.EqualizerProfileGame
public import Patience.ProfileAmplification
import Mathlib.Data.Fin.Rev

/-! # The single grid game realizing the coupled-copy rank bands
Even with arbitrary identity padding, the same game serves every admissible
band width and rank. Only the number of original copies and their input
matrix are fixed before constructing the game. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
open Patience.Profile
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public noncomputable def bandIndex {k l : ℕ} (h : k+1 ≤ l*Fintype.card ι) :
    Fin (k+1) ↪ Fin l × ι := by
  let e : (Fin l × ι) ≃ Fin (l*Fintype.card ι) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨fun c => e.symm (Fin.castLE h c),fun i j hij => by
    have hx := e.symm.injective hij
    exact Fin.ext (congrArg (Fin.val (n:=l*Fintype.card ι)) hx)⟩

/-- From a concrete unimodular grid A with maximum inverse entry M at (a,b),
t=s+1 adjacent copies and p identity padding slots give ONE full game. At
rank k+1 up to l*card(ι), its cost is at least M^t/(M^l times the explicit
polynomial loss). The quantifiers on ranks and l are *after* the game. -/
public theorem chain_profile {q s p h : ℕ} (hq : 0 < q)
    (hsize : 128*((s+1)*Fintype.card ι+p) ≤ 4^h) (A : Matrix ι ι ℤ)
    (hu : IsUnit A) (hg : ∀ i j, 0 ≤ A i j ∧ A i j ≤ q)
    (a b : ι) (M : ℤ) (hM : 1≤M) (hmax : ∀ i j, |A⁻¹ i j| ≤ M) (he : |A⁻¹ a b|=M) :
    let J := (Fin (s+1) × ι) ⊕ Fin p
    ∃ G : Matrix (Actions J h) (Actions J h) ℝ, IsPayoffGrid q G ∧ UniqueFull G ∧
      ∀ l k : ℕ, l≤s+1 → k+1≤l*Fintype.card ι →
        (M:ℝ)^(s+1) / ((M:ℝ)^l * bandFactor ((s+1)*Fintype.card ι+p) h) ≤ gameRankCost G (k+1) := by
  intro J
  let C := chain (s+1) A a b
  let P := padIdentity C p
  let u : Fin (s+1) × ι := (Fin.last s,a)
  let v : Fin (s+1) × ι := (0,b)
  have AB := mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp hu)
  have huC : IsUnit C := chain_unit _ _ _ _ _ AB
  obtain ⟨bound,eq⟩ := chain_max (s:=s) A A⁻¹ a b AB M hM hmax he
  have hm (i j) : |C⁻¹ i j| ≤ |C⁻¹ u v| := by
    change _ ≤ |(chain (s+1) A a b)⁻¹ (Fin.last s,a) (0,b)|; rw [eq]; exact bound i j
  have hgC : IsPayoffGrid q (realMatrix C) := by
    intro i j
    obtain ⟨h0,h1⟩ := chain_grid A a b q (by exact_mod_cast hq) hg i j
    refine ⟨(C i j).toNat,?_,?_⟩
    · exact_mod_cast (show ((C i j).toNat:ℤ) ≤ q by rw [Int.toNat_of_nonneg h0]; exact h1)
    · change (C i j : ℝ) = _; exact_mod_cast (Int.toNat_of_nonneg h0).symm
  have hcard : Fintype.card J = (s+1)*Fintype.card ι+p := by simp [J]
  obtain ⟨G,hgG,hfull,hprof⟩ := inverse_to_profile q h hq (hcard ▸ hsize) P (padIdentity_unit huC p)
    (padIdentity_grid q hq C hgC p) (.inl u) (.inl v) (padIdentity_max huC u v hm p)
  refine ⟨G,hgG,hfull,?_⟩
  intro l k hl hk
  let e := bandIndex hk
  let E : Fin (k+1) ↪ J := ⟨fun c => .inl (Fin.castLE hl (e c).1,(e c).2),by
    intro i j hij
    have h₁ := congrArg Prod.fst (Sum.inl_injective hij)
    have h₂ := congrArg Prod.snd (Sum.inl_injective hij)
    exact e.injective (Prod.ext (Fin.ext (congrArg (Fin.val (n:=s+1)) h₁)) h₂)⟩
  let F : Fin (k+1) ↪ J := ⟨fun c => .inl ((Fin.castLE hl (e c).1).rev,(e c).2),by
    intro i j hij
    have h₁ := Fin.rev_injective (congrArg Prod.fst (Sum.inl_injective hij))
    have h₂ := congrArg Prod.snd (Sum.inl_injective hij)
    exact e.injective (Prod.ext (Fin.ext (congrArg (Fin.val (n:=s+1)) h₁)) h₂)⟩
  have hrow (c : Fin (k+1)) (j : J) : |(realMatrix P⁻¹) (E c) j| ≤ (M:ℝ)^l := by
    change |(((padIdentity C p)⁻¹ _ j : ℤ) : ℝ)| ≤ _
    rw [padIdentity_inv huC]
    rcases j with ⟨g,y⟩|j
    · exact_mod_cast terminal_rows_initial_cols A A⁻¹ a b AB M hM hmax
        (Fin.castLE hl (e c).1) g (e c).2 y (Or.inl (e c).1.isLt)
    · change |((0:ℤ):ℝ)| ≤ _; simp only [Int.cast_zero,abs_zero]; positivity
  have hcol (c : Fin (k+1)) (i : J) : |(realMatrix P⁻¹) i (F c)| ≤ (M:ℝ)^l := by
    change |(((padIdentity C p)⁻¹ i _ : ℤ) : ℝ)| ≤ _
    rw [padIdentity_inv huC]
    rcases i with ⟨g,y⟩|i
    · have hl' : s+1 ≤ (Fin.castLE hl (e c).1).rev.val+l := by
        simp [Fin.rev]; have ht := (e c).1.isLt; omega
      exact_mod_cast terminal_rows_initial_cols A A⁻¹ a b AB M hM hmax
        g (Fin.castLE hl (e c).1).rev y (e c).2 (Or.inr hl')
    · change |((0:ℤ):ℝ)| ≤ _; simp only [Int.cast_zero,abs_zero]; positivity
  have h := hprof k ((M:ℝ)^l) (by positivity) E F hrow hcol
  have hmag : |(realMatrix P⁻¹) (.inl u) (.inl v)| = (M:ℝ)^(s+1) := by
    change |(((padIdentity C p)⁻¹ _ _ : ℤ):ℝ)| = _
    rw [padIdentity_inv huC]; change |((C⁻¹ u v : ℤ):ℝ)| = _; exact_mod_cast eq
  rwa [hmag,hcard] at h

end Patience.Conversion
