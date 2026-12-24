module
public import Patience.EqualizerBimatrixSelection
/-! # Exact common denominators on each best-reply face -/
open Matrix Set Patience.Upper
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Enumerate the positive support of an actual vertex; its active-kernel
condition remains injective after restriction, with no assumption on slacks. -/
public theorem face_active_system {b : ℕ} (e : Fin (b+1) ↪ ι) (P : Matrix ι κ ℝ)
    (old : ι → ℝ) (other : κ → ℝ) (j₀ : κ) (x : ι → ℝ)
    (hf : Face P old other j₀ x) (hr : range e={i | 0<x i})
    (hm : ∀ u w,Face P old other j₀ u → Face P old other j₀ w →
      (∀ i,x i=(u i+w i)/2) → u=w) :
    ∃ f : Fin (b+1) ↪ κ, (∀ i,(x ᵥ* P) (f i)=(x ᵥ* P) j₀) ∧
      (activeMatrix (Matrix.of fun i j => P (e j) (f i))).det ≠ 0 := by
  classical
  let z := x ∘ e
  have he : extendByZero e z=x := by
    funext i; by_cases hi : i∈range e
    · obtain ⟨j,rfl⟩ := hi; exact extend_at ..
    · rw [extend_out _ _ _ hi]; rw [hr] at hi; exact le_antisymm (hf.1.1 i) (le_of_not_gt hi)
  have hP : x ᵥ* P = z ᵥ* (P.submatrix e id) := he ▸ extend_payoffs e P z
  obtain ⟨f,ht,hd⟩ := choose_active_rows (P.submatrix e id) z ((x ᵥ* P) j₀) (fun h t hs ht => by
    obtain ⟨hz,ht'⟩ := face_direction_zero P old other j₀ x hf hm (extendByZero e h) t
      ((extend_sum e h).trans hs) (fun i hi => extend_out _ _ _ (by rw [hr]; exact not_lt.mpr hi.le)) (by
        intro j hj; rw [extend_payoffs]; exact ht j (by rw [←hP]; exact hj))
    exact ⟨funext fun i => (extend_at e h i).symm.trans (congrFun hz (e i)),ht'⟩)
  exact ⟨f,fun i => (congrFun hP _).trans (ht i),hd⟩

/-- At a vertex of the feasible best-response face, there is one bounded
integer clearing all its probabilities and the maximized opponent payoff. -/
public theorem face_denominator (G : Matrix ι κ ℤ) (q : ℝ)
    (hG : ∀ i j, (G i j:ℝ) ∈ Icc 0 q)
    (old : ι → ℝ) (other : κ → ℝ) (j₀ : κ) (x : ι → ℝ)
    (hx' : Face (G.map (fun z : ℤ => (z:ℝ))) old other j₀ x)
    (hext : ∀ u w,Face (G.map (fun z : ℤ => (z:ℝ))) old other j₀ u →
      Face (G.map (fun z : ℤ => (z:ℝ))) old other j₀ w →
      (∀ i,x i=(u i+w i)/2) → u=w) :
    ∃ d : ℤ, 0<d ∧ (d:ℝ)≤heightBound q (min (Fintype.card ι) (Fintype.card κ)) ∧
      (∃ a : ℤ,(d:ℝ)*(x ᵥ* (G.map (fun z : ℤ => (z:ℝ)))) j₀=a) ∧
      ∀ i,∃ a : ℤ,(d:ℝ)*x i=a := by
  classical
  let P := G.map (fun z : ℤ => (z:ℝ))
  let v := (x ᵥ* P) j₀
  have hx := hx'.1
  obtain ⟨b,e,he,_⟩ := exists_support_enum x hx
  obtain ⟨f,hf,hdet⟩ := face_active_system e P old other j₀ x hx' he hext
  let K : Matrix (Fin (b+1)) (Fin (b+1)) ℤ := Matrix.of fun i j => G (e j) (f i)
  have hcast : (activeMatrix K).map (fun z : ℤ => (z : ℝ)) =
      activeMatrix (Matrix.of fun i j => P (e j) (f i)) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [K, activeMatrix, P]
  have hn : (activeMatrix K).det ≠ 0 := by
    intro h
    apply hdet
    rw [← hcast, ← Int.cast_det, h, Int.cast_zero]
  have hcard' : b+1 ≤ min (Fintype.card ι) (Fintype.card κ) := le_min
    (by simpa using Fintype.card_le_of_injective _ e.injective)
    (by simpa using Fintype.card_le_of_injective _ f.injective)
  have hxout (i : ι) (hi : i ∉ range e) : x i = 0 := by
    rw [he] at hi
    exact le_antisymm (le_of_not_gt hi) (hx.1 i)
  have hbas (a : ι → ℝ) (ha : ∀ i, i ∉ range e → a i = 0) :
      ∑ j, a (e j) = ∑ i, a i := by
    refine Fintype.sum_of_injective e e.injective (fun j => a (e j)) a ?_ ?_
    · intro i hi; exact ha i hi
    · intro j; rfl
  let X : Fin (b+1+1) → ℝ := Fin.cons v (fun i => x (e i))
  let rhs : Fin (b+1+1) → ℤ := Fin.cons 1 (fun _ => 0)
  have hsys : (activeMatrix K).map (fun z : ℤ => (z : ℝ)) *ᵥ X = fun i => (rhs i : ℝ) := by
    rw [hcast]; ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]; simpa [X, rhs, activeMatrix] using (hbas x hxout).trans hx.2
    | succ i =>
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp only [X, rhs, activeMatrix, of_apply, Fin.cons_succ, Fin.cons_zero, neg_one_mul, Int.cast_zero]
      have h := (hbas (fun r => x r * P r (f i)) (fun r hr => by rw [hxout r hr, zero_mul])).trans (hf i)
      simpa only [mul_comm, neg_add_eq_zero] using h.symm
  obtain ⟨d,hd,hle,hclears⟩ := active_common_denominator K q
    (fun i j => hG (e j) (f i)) rhs X hsys hn
  refine ⟨d, hd, hle.trans (heightBound_mono q hcard'), hclears 0, fun i => ?_⟩
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi; exact hclears j.succ
  · exact ⟨0, by rw [hxout i hi, mul_zero, Int.cast_zero]⟩

end Patience.Bimatrix
