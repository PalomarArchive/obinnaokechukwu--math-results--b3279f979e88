module
public import Patience.PrimitiveScalar
public import Patience.PrimitiveMinimal
public import Patience.PrimitiveIID
import Mathlib.Logic.Equiv.Set

/-! # Modular rank-loss bounds for a fresh signed Bernoulli column -/

namespace Patience.Primitive
open Matrix FiniteLaw Module

/-- A real rank assumption is not needed: even a deficient prefix has at least
h−j mutually independent modular normal equations. -/
public theorem exists_normal_frame {k : Type} [Field k] {h j d : ℕ}
    (M : Matrix (Fin h) (Fin j) k) (hd : d+j ≤ h) :
    ∃ U : Matrix (Fin d) (Fin h) k, LinearIndependent k U.row ∧ U*M=0 := by
  classical
  let T := M.vecMulLinear
  let K := T.ker
  have he := T.finrank_range_add_finrank_ker
  have hR := Submodule.finrank_le T.range
  simp only [Module.finrank_pi,Fintype.card_fin] at he hR
  have hdim : d ≤ finrank k K := by dsimp [K]; omega
  let B := Module.finBasis k K
  let e : Fin d ↪ Fin (finrank k K) := ⟨Fin.castLE hdim,Fin.castLE_injective hdim⟩
  let U : Matrix (Fin d) (Fin h) k := Matrix.of fun i => (B (e i)).val
  refine ⟨U,?_,?_⟩
  · exact (B.linearIndependent.comp e e.injective).map' K.subtype K.ker_subtype
  · ext i j
    exact congrFun (B (e i)).property j

/-- Independent field-valued coordinate encodings: an affine subspace whose normal
matrix has d independent rows captures at most p^d when all coordinate atoms are ≤p.
The coordinate alphabets and shifts may differ by position. -/
public theorem pivot_capture {k a : Type} [Field k] [Fintype a] {h d : ℕ}
    (U : Matrix (Fin d) (Fin h) k) (hU : LinearIndependent k U.row)
    (code : Fin h → (a ↪ k)) (μ : FiniteLaw a) (p : ℝ) (hp : 0 ≤ p) (hμ : ∀ z, μ.weight z ≤ p) :
    (independent (fun _ : Fin h => μ)).prob (fun x => U *ᵥ (fun j => code j (x j)) = 0) ≤ p^d := by
  classical
  obtain ⟨f,hf⟩ := exists_nonsingular_minor U (by simpa using hU.rank_matrix)
  let T := Set.range f
  let b := (Tᶜ : Set (Fin h))
  let e : (Fin d ⊕ b) ≃ Fin h :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl T)
  have he (z : Fin d) : e (.inl z)=f z := rfl
  let V := U.submatrix id f
  let off (y : b → a) (i : Fin d) := ∑ j : b, U i (e (.inr j))*code (e (.inr j)) (y j)
  have hs (x : Fin d → a) (y : b → a) :
      U *ᵥ (fun z => code z (((Sum.elim x y) ∘ e.symm) z)) =
        V *ᵥ (fun j => code (f j) (x j)) + off y := by
    ext i; unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp (fun z => U i z*code z (((Sum.elim x y) ∘ e.symm) z))]
    simp [Fintype.sum_sum_type,he,V,off]
  refine (iid_pivot_fiber μ e p hp hμ _ ?_).trans_eq (by rw [Fintype.card_fin])
  intro y x z hx hz
  rw [hs] at hx hz
  have ht := Matrix.mulVec_injective_of_det_ne_zero hf (add_right_cancel (hx.trans hz.symm))
  exact funext fun i => (code (f i)).injective (congrFun ht i)

private theorem memb_capture {k a : Type} [Field k] [Fintype a] {h j d : ℕ}
    (M : Matrix (Fin h) (Fin j) k) (U : Matrix (Fin d) (Fin h) k) (hz : U*M=0)
    (μ : FiniteLaw a) (col : a → Fin h → k) :
    μ.prob (fun x => col x ∈ M.mulVecLin.range) ≤ μ.prob (fun x => U *ᵥ col x = 0) := by
  classical
  unfold prob
  apply Finset.sum_le_sum; intro x _
  by_cases h : col x ∈ M.mulVecLin.range
  · obtain ⟨v,hv⟩ := h
    have he : U *ᵥ col x = 0 := by rw [← hv,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]
    simp [he,show col x ∈ M.mulVecLin.range from ⟨v,hv⟩]
  · by_cases H : U *ᵥ col x = 0 <;> simp [h,H,μ.nonneg]

/-- Actual sparse stochastic column (arbitrary shifts and signed unit moves): a loss
against any preceding j columns has probability ≤(1−u)^d for d+j≤h. -/
public theorem early_loss_bound {p h j d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin h) (Fin j) (ZMod p)) (hd : d+j ≤ h) (base step : Fin h → ZMod p)
    (hs : ∀ i, step i ≠ 0) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (bits (Fin h) u hu (by linarith)).prob (fun x =>
      (fun i => base i + if x i then step i else 0) ∈ M.mulVecLin.range) ≤ (1-u)^d := by
  obtain ⟨U,hU,hZ⟩ := exists_normal_frame M hd
  let code (i : Fin h) : Bool ↪ ZMod p := ⟨fun z => base i + if z then step i else 0,by
    intro x y; cases x <;> cases y <;> simp [hs]⟩
  refine (memb_capture M U hZ (bits (Fin h) u hu (by linarith)) (fun x i => code i (x i))).trans ?_
  apply pivot_capture U hU code (coin u hu _) (1-u) (by linarith)
  intro x; cases x <;> simp [coin_weight]; linarith

/-- The stronger later-column estimate uses only a genuine support lower bound for
normals to M; the normal equations and the disjoint pivots are constructed. -/
public theorem supported_loss_bound {p h j d g l : ℕ} [Fact p.Prime]
    (M : Matrix (Fin h) (Fin j) (ZMod p)) (hd : d+j ≤ h)
    (hmin : ∀ v : Fin h → ZMod p, v ≠ 0 → v ᵥ* M=0 → g ≤ (rowSupport v).card)
    (hl : 0<l) (hbudget : ∀ a<l, a*d < g) (base step : Fin h → ZMod p)
    (hs : ∀ i, step i ≠ 0) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (bits (Fin h) u hu.le (by linarith)).prob (fun x =>
      (fun i => base i + if x i then step i else 0) ∈ M.mulVecLin.range) ≤
      (1/(p:ℝ)+Real.exp 1/Real.sqrt (u*l))^d := by
  classical
  obtain ⟨U,hU,hZ⟩ := exists_normal_frame M hd
  let C := U*Matrix.diagonal step
  let b := U *ᵥ base
  have hcs (v : Fin d → ZMod p) (hv : v ≠ 0) :
      g ≤ (Finset.univ.filter fun i => (v ᵥ* C) i ≠ 0).card := by
    have hn : v ᵥ* U ≠ 0 := fun he => hv (Matrix.vecMul_injective_iff.mpr hU (he.trans (Matrix.zero_vecMul U).symm))
    have hk : (v ᵥ* U) ᵥ* M = 0 := by rw [Matrix.vecMul_vecMul,hZ,Matrix.vecMul_zero]
    simpa [rowSupport,C,← Matrix.vecMul_vecMul,Matrix.vecMul_diagonal,hs] using hmin _ hn hk
  have he (x : Fin h → Bool) :
      U *ᵥ (fun i => base i + if x i then step i else 0) = sumIncrements b C x := by
    funext i
    simp only [sumIncrements,Pi.add_apply,Finset.sum_apply]
    change (∑ z, U i z*(base z + if x z then step z else 0)) =
      (∑ z, U i z*base z) + (∑ z, (if x z then C.col z else 0) i)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z _
    cases x z <;> simp [C,mul_add]
  refine (memb_capture M U hZ _ _).trans ?_
  rw [prob_congr _ (E := fun x => U *ᵥ (fun i => base i + if x i then step i else 0) = 0)
    (F := fun x => sumIncrements b C x = 0) (fun x => by rw [he x])]
  exact supported_subspace_concentration hl b C hcs hbudget u hu hu'

end Patience.Primitive
