module
public import Patience.EqualizerBimatrixUnique
public import Patience.Rank

/-! # Strategic inequivalence and the two players' rank costs -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Two added rows and one core column already forbid any positive rescaling
of the game to zero sum after arbitrary passive payoff shifts. -/
public theorem not_rescalable [Nonempty ι] (G : Matrix ι ι ℝ) (α β : ℝ) (ha : 0<α) (hb : 0<β) :
    ¬∃ r c : Act ι → ℝ, ∀ i j, α*rowPay G i j+β*colPay G i j=r i+c j := by
  rintro ⟨r,c,h⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h₁ := h (.inr false) (.inl i)
  have h₂ := h (.inr true) (.inl i)
  have h₃ := h (.inr false) (.inr false)
  have h₄ := h (.inr true) (.inr false)
  simp only [rowPay,colPay,Matrix.of_apply,ite_true,mul_one,mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  simp at h₄
  linarith

/-- Inserting actions and shrinking each old coordinate by a common
factor no larger than one cannot decrease reciprocal rank cost at any
rank present in the original positive list. -/
public theorem extend_rankCost (p : ι → ℝ) (a b d : ℝ) (hd : 1≤d) (k : ℕ)
    (hk : k < (positiveSupport p).card) :
    rankCost p (k+1) ≤ rankCost (extendStrat p a b d) (k+1) := by
  classical
  let z := extendStrat p a b d
  let r := rankProb p (k+1)
  let A := (positiveSupport p).filter (fun i => p i ≤ r)
  let B := (positiveSupport z).filter (fun j => z j ≤ r)
  have hA : k+1 ≤ A.card := (rankProb_succ_le_iff_count p hk r).mp le_rfl
  have hd0 := zero_lt_one.trans_le hd
  have sub : A.map (Function.Embedding.inl : ι ↪ Act ι) ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hpi,hpr⟩ := Finset.mem_filter.mp hi
    have hp := (mem_positiveSupport p i).mp hpi
    have hle : p i/d ≤ p i := (div_le_iff₀ hd0).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd hp.le])
    exact Finset.mem_filter.mpr ⟨(mem_positiveSupport z _).mpr (div_pos hp hd0),hle.trans hpr⟩
  have hB : k+1 ≤ B.card := hA.trans (by simpa using Finset.card_le_card sub)
  have hz : k < (positiveSupport z).card := Nat.lt_of_succ_le (hB.trans (Finset.card_le_card (Finset.filter_subset ..)))
  have htop := (rankProb_succ_le_iff_count z hz r).mpr hB
  exact inv_anti₀ (rankProb_succ_pos z (by simpa using hz)) htop

/-- Source's transfer preserves simultaneous patience on the *unique*
bimatrix equilibrium, not just a specially chosen equilibrium among many. -/
public theorem transfer_binary [Nonempty ι] (G : Matrix ι ι ℝ) (hg : IsPayoffGrid 1 G)
    {p z : ι → ℝ} {v : ℝ} (h : SaddleAt G p z v) (hv : 0<v) (hv' : v<1)
    (hp : ∀ i, 0<p i) (hz : ∀ i, 0<z i)
    (hun : ∀ x y, SaddleAt G x y v → x=p ∧ y=z) :
    IsPayoffGrid 1 (rowPay G) ∧ IsPayoffGrid 1 (colPay G) ∧
    (∀ x y, Nash (rowPay G) (colPay G) x y ↔ x=rowStrat p v ∧ y=colStrat z v) ∧
    (∀ i, 0<rowStrat p v i) ∧ (∀ i, 0<colStrat z v i) ∧
    (∀ k, k < Fintype.card ι → rankCost p (k+1) ≤ rankCost (rowStrat p v) (k+1) ∧
      rankCost z (k+1) ≤ rankCost (colStrat z v) (k+1)) := by
  have hh := full_extension hp hz hv
  refine ⟨(binary_payoffs G hg).1,(binary_payoffs G hg).2,extension_iff G h hv hv' hun,hh.1,hh.2,?_⟩
  intro k hk
  have e₁ : positiveSupport p = Finset.univ := by ext i; simp [hp]
  have e₂ : positiveSupport z = Finset.univ := by ext i; simp [hz]
  exact ⟨extend_rankCost p 1 v (2+v) (by linarith) k (by simpa only [e₁,Finset.card_univ] using hk),
    extend_rankCost z v v (1+2*v) (by linarith) k (by simpa only [e₂,Finset.card_univ] using hk)⟩

end Patience.Bimatrix
