module
public import Patience.EqualizerRankPad

/-! # Finite prescribed-rank lower bounds via a padded unimodular core
This is the model-independent finite ingredient of §6.1. The large inverse
and available order may be supplied by any separate construction. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem padding_mass {A : Matrix ι ι ℤ} (hu : IsUnit A) (p : ℕ)
    (v : ι ⊕ Fin p → ℤ) (j : ι ⊕ Fin p → Bool) (D : ℝ) (u : Fin p)
    (h0 : 0 ≤ v (.inr u)) (hD : (v (.inr u) : ℝ) ≤ D) (hDp : 0 ≤ D) :
    let z := realVector v-bitVec j
    |(realMatrix ((padIdentity A p)⁻¹) *ᵥ z) (.inr u)| ≤ D+1 ∧
    |((realMatrix ((padIdentity A p)⁻¹))ᵀ *ᵥ z) (.inr u)| ≤ D+1 := by
  intro z
  obtain ⟨e₁,e₂⟩ := padIdentity_solve hu p z u
  rw [e₁,e₂,and_self]
  have h0' : 0 ≤ (v (.inr u) : ℝ) := by exact_mod_cast h0
  change |(v (.inr u) : ℝ)-bitEntry (j (.inr u))| ≤ D+1
  cases hh : j (.inr u) <;> simp [bitEntry] <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Square full-equilibrium and rectangular arbitrary-equilibrium extrema,
at any one-based rank with at least that many padding slots. No assumption
is made about probabilities or the resulting game. -/
public theorem prescribed_rank_lower {q h p k m n N : ℕ} [NeZero m] [NeZero n] [NeZero N]
    (hq : 0 < q) (hsize : 128*(Fintype.card ι+p) ≤ 4^h) (hk : k+1 ≤ p)
    (hN : Fintype.card ι+p+8*(6*h+1)+1=N) (hm : N ≤ m) (hn : N ≤ n)
    (A : Matrix ι ι ℤ) (hu : IsUnit A) (hg : IsPayoffGrid q (realMatrix A)) (a b : ι)
    (hmax : ∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) :
    let D := 16*((Fintype.card ι+p : ℕ):ℝ)^2+1
    |(realMatrix A⁻¹) a b|/D ≤ U q (k+1) N ∧ |(realMatrix A⁻¹) a b|/D ≤ P q (k+1) m n := by
  intro D
  let J := ι ⊕ Fin p
  have hcard : Fintype.card J = Fintype.card ι+p := by simp [J]
  obtain ⟨v,w,i,j,G,X,Y,L,hv,hw,hgG,hM,hX,hY,hs,_,_,hxc,hyc,hLX,hLY⟩ :=
    inverse_to_game q h hq (hcard ▸ hsize) (padIdentity A p) (padIdentity_unit hu p)
      (padIdentity_grid q hq A hg p) (.inl a) (.inl b) (padIdentity_max hu a b hmax p)
  have hMG : |(realMatrix A⁻¹) a b| ≤ L := by rwa [padIdentity_inv hu] at hM
  have hN' : Fintype.card (Actions J h)=N := by rw [card_actions,hcard,hN]
  have hL : 1 < L := by
    have hz := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hX i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← hLX] at hz
    apply lt_of_lt_of_le _ hz
    exact_mod_cast (by rw [hN']; omega : 1 < Fintype.card (Actions J h))
  have hLp : 0 < L := zero_lt_one.trans hL
  let x := normalizeMass X
  let y := normalizeMass Y
  let t : ℝ := (q+L⁻¹)/2
  have ht : 2*t-q=L⁻¹ := by dsimp [t]; ring
  have hxpos := normalizeMass_pos X (fun i => zero_lt_one.trans_le (hX i))
  have hypos := normalizeMass_pos Y (fun i => zero_lt_one.trans_le (hY i))
  have hxy := (hs x y t).mpr ⟨rfl,rfl,ht⟩
  have hun : UniqueFull G := ⟨x,y,t,hxy,hxpos,hypos,fun z w u he =>
    let hh := (hs z w u).mp he; ⟨hh.1,hh.2.1,by linarith [hh.2.2]⟩⟩
  have hval := gameRankCost_unique x y t hxy (fun z w u he =>
    let hh := (hs z w u).mp he; ⟨hh.1,hh.2.1⟩) (k+1)
  let E : Fin (k+1) ↪ Actions J h := ⟨fun c => some (.inr (.inl (.inr (Fin.castLE hk c)))),by
    intro i j hh
    have z : Fin.castLE hk i = Fin.castLE hk j :=
      Sum.inr_injective (Sum.inl_injective (Sum.inr_injective (Option.some.inj hh)))
    exact Fin.ext (congrArg (Fin.val (n := p)) z)⟩
  let C : ℝ := 16*((Fintype.card ι+p : ℕ):ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have get {b : ι} {v : J → ℤ} {T : ℤ} (u : Fin p)
      (hv : ∀ j : J, (if j=.inl b then T else 0) ≤ v j ∧
        v j ≤ (if j=.inl b then T else 0)+16*(Fintype.card J:ℤ)^2) :
      0 ≤ v (.inr u) ∧ (v (.inr u):ℝ) ≤ C := by
    have zz := hv (.inr u)
    simp only [reduceCtorEq,ite_false,zero_add,hcard] at zz
    exact ⟨zz.1,by dsimp [C]; exact_mod_cast zz.2⟩
  have hxe (c : Fin (k+1)) : x (E c) ≤ D/L := by
    let u := Fin.castLE hk c
    have hbox := get u hw
    have z := (padding_mass hu p w i C u hbox.1 hbox.2 hC).2
    change (∑ l,X l)⁻¹*X (some (.inr (.inl (.inr u)))) ≤ D/L
    rw [← hLX,hxc,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right z hLp.le
  have hye (c : Fin (k+1)) : y (E c) ≤ D/L := by
    let u := Fin.castLE hk c
    have hbox := get u hv
    have z := (padding_mass hu p v j C u hbox.1 hbox.2 hC).1
    change (∑ l,Y l)⁻¹*Y (some (.inr (.inl (.inr u)))) ≤ D/L
    rw [← hLY,hyc,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right z hLp.le
  have hDD : 0 ≤ D := by dsimp [D]; positivity
  have hlow : |(realMatrix A⁻¹) a b|/D ≤ gameRankCost G (k+1) := by
    rw [hval]
    exact (div_le_div_of_nonneg_right hMG hDD).trans
      (le_min (cost_lower_of_slots x E hxpos hxe) (cost_lower_of_slots y E hypos hye))
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have h0 : 0 < t := by dsimp [t]; positivity
  have htq : t < q := by dsimp [t]; linarith [inv_lt_one_of_one_lt₀ hL]
  exact ⟨hlow.trans (gameRankCost_le_U_of_card hgG hun hN' hN' (k+1)),
    hlow.trans (gameRankCost_le_P_rect hgG hxy h0 htq (hN'.le.trans hm) (hN'.le.trans hn) (k+1))⟩

end Patience.Conversion
