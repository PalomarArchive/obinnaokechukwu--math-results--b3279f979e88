module
public import Patience.ButsonMinorPointFactorCut

/-! # The actual first double sum in Harper's minor-arc proof

Harper, Compos. Math. 152 (2016), §3. The exact finite reindexing uses
the unique ordered smooth factor pair. The discarded small-factor
range is bounded by the actual friable cardinality, with no
unproved bound on that cardinality. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

theorem mem_friables_iff {X a : ℕ} {y : ℝ} :
    a∈friables X y ↔ a≤X ∧ 0<a ∧ ∀ p : ℕ, p.Prime → p∣a → (p:ℝ)≤y := by
  simp only [friables,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem friables_mul_mem_iff {X m n : ℕ} {y : ℝ} (hprod : m*n≤X) :
    m*n∈friables X y ↔ m∈friables X y ∧ n∈friables X y := by
  simp only [mem_friables_iff]
  constructor
  · rintro ⟨_,hpos,hp⟩
    have hm := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
    have hn := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    exact ⟨⟨(Nat.le_mul_of_pos_right _ hn).trans hprod,hm,fun p hq hd =>
      hp p hq (dvd_mul_of_dvd_left hd _)⟩,
      ⟨(Nat.le_mul_of_pos_left _ hm).trans hprod,hn,fun p hq hd =>
      hp p hq (dvd_mul_of_dvd_right hd _)⟩⟩
  · rintro ⟨⟨_,hm,hs⟩,⟨_,hn,ht⟩⟩
    exact ⟨hprod,Nat.mul_pos hm hn,fun p hp hd =>
      ((Nat.Prime.dvd_mul hp).1 hd).elim (hs p hp) (ht p hp)⟩

/-- The source's full factor pair domain before the dyadic splitting.
The bound m≤Ty follows from the actual largest prime factor. -/
def minorOrderedPairs (X : ℕ) (y B T : ℝ) : Finset (ℕ×ℕ) := by
  classical
  exact (friables X y ×ˢ friables X y).filter (fun w =>
    B≤(w.1:ℝ)*(w.2:ℝ) ∧ w.1*w.2≤X ∧ orderedFactorAt T w.1 w.2)

theorem minorOrderedPairs_left_le {X : ℕ} {y B T : ℝ} {w : ℕ×ℕ}
    (hT : 1≤T) (hw : w∈minorOrderedPairs X y B T) :
    (w.1:ℝ) ≤ T*y := by
  classical
  have ⟨hs,_,_,_,hm,hdiv,_⟩ := Finset.mem_filter.mp hw
  have hd : 1<w.1 := by exact_mod_cast hT.trans_lt hm
  have hP := Nat.prime_maxPrimeFac_of_one_lt hd
  have hPy : (w.1.maxPrimeFac:ℝ) ≤ y :=
    (mem_friables_iff.mp (Finset.mem_product.mp hs).1).2.2 _ hP Nat.maxPrimeFac_dvd
  have hfac : ((w.1/w.1.maxPrimeFac:ℕ):ℝ)*(w.1.maxPrimeFac:ℝ) = w.1 := by
    exact_mod_cast Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  rw [← hfac]
  exact mul_le_mul hdiv hPy (by positivity) (by linarith)

/-- The main double sum is a literal reindexing of the actual upper
part of the original sum; no multiplicities, approximants, or phases
are lost. Taking B=x/(qL) and T=qLy gives the first sum in Harper §3. -/
theorem minorOrderedPairs_sum (X : ℕ) (y B T : ℝ) (hT : 1≤T) (hBT : T<B)
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ w ∈ minorOrderedPairs X y B T, f (w.1*w.2)) =
      ∑ z ∈ (friables X y).filter (fun z : ℕ => B≤(z:ℝ)), f z := by
  classical
  apply Finset.sum_bij (fun w _ => w.1*w.2)
  · intro w hw
    obtain ⟨hs,hB,hX,_⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(friables_mul_mem_iff hX).2 (Finset.mem_product.mp hs),
      by exact_mod_cast hB⟩
  · intro w hw v hv he
    have hB := (Finset.mem_filter.mp hw).2.1
    have hz : T < ((w.1*w.2:ℕ):ℝ) := by exact_mod_cast hBT.trans_le hB
    obtain ⟨u,_,hu⟩ := existsUnique_orderedFactorAt T (w.1*w.2) hT hz
    exact (hu w ⟨rfl,(Finset.mem_filter.mp hw).2.2.2⟩).trans
      (hu v ⟨he.symm,(Finset.mem_filter.mp hv).2.2.2⟩).symm
  · intro z hz
    obtain ⟨hs,hB⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨m,n⟩,he,ht⟩ := (existsUnique_orderedFactorAt T z hT (hBT.trans_le hB)).exists
    have hX : m*n≤X := he ▸ (mem_friables_iff.mp hs).1
    have hp := (friables_mul_mem_iff (y:=y) hX).1 (he ▸ hs)
    refine ⟨(m,n),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp,?_⟩,he⟩
    refine ⟨?_,hX,ht⟩
    change B≤(m:ℝ)*(n:ℝ)
    simpa only [← Nat.cast_mul,he] using hB
  · intro w hw
    rfl

private theorem norm_smoothCircleChar (t : ℝ) : ‖smoothCircleChar t‖=1 := by
  simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]

/-- Harper's discarded range, with its exact finite cardinality as
an error bound. A separate friable-count theorem is needed to make
that error a power saving relative to Ψ(X,y). -/
theorem smoothCircleWave_sub_factor_sum (X : ℕ) (y B T θ : ℝ)
    (hT : 1≤T) (hBT : T<B) :
    ‖smoothCircleWave X y θ -
      ∑ w ∈ minorOrderedPairs X y B T, smoothCircleChar ((w.1:ℝ)*(w.2:ℝ)*θ)‖ ≤
      ((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card := by
  classical
  let f (z : ℕ) := smoothCircleChar ((z:ℝ)*θ)
  change ‖(∑ z ∈ friables X y, f z) -
      ∑ w ∈ minorOrderedPairs X y B T, smoothCircleChar ((w.1:ℝ)*(w.2:ℝ)*θ)‖ ≤ _
  simp only [← Nat.cast_mul]
  change ‖(∑ z ∈ friables X y, f z) -
      ∑ w ∈ minorOrderedPairs X y B T, f (w.1*w.2)‖ ≤ _
  rw [minorOrderedPairs_sum X y B T hT hBT]
  rw [← Finset.sum_filter_add_sum_filter_not (friables X y) (fun z : ℕ => B≤(z:ℝ)) f, add_sub_cancel_left]
  simp only [not_le]
  exact (norm_sum_le _ _).trans (by simp [f,norm_smoothCircleChar])

end
end Patience.Sharp
