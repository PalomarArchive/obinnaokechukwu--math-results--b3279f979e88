module
public import Patience.ButsonShortIntervalPrimeFactors
/-! # What the analytic theorem must supply for three friable summands
The finite counts and the extraction of an actual triple are proved here.
The asymptotic and the uniform lower bound on the singular factors are
analytic inputs, not new axioms or hidden formalized facts. -/
@[expose] public section
namespace Patience.Sharp
open Real Filter Finset
open scoped Topology
noncomputable section

/-- Positive y-friable integers up to N, using a real inclusive bound y on
prime divisors (so there is no floor/strict-endpoint mismatch). -/
def friables (N : ℕ) (y : ℝ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter (fun a => 0<a ∧ ∀ p : ℕ, p.Prime → p∣a → (p:ℝ)≤y)

def smoothTriples (N : ℕ) (y : ℝ) : Finset (ℕ×ℕ×ℕ) := by
  classical
  let S := friables N y
  exact (S ×ˢ (S ×ˢ S)).filter (fun u => u.1+u.2.1+u.2.2=N)

theorem friable_count_pos {N : ℕ} (hN : 0<N) (y : ℝ) : 0<(friables N y).card := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by decide,?_⟩⟩
  intro p hp hd
  exact (hp.not_dvd_one hd).elim

theorem positive_triples_iff (N : ℕ) (y : ℝ) : 0<(smoothTriples N y).card ↔
    ∃ a b c : ℕ, a+b+c=N ∧ ∀ u∈[a,b,c], 0<u ∧ ∀ p : ℕ, p.Prime → p∣u → (p:ℝ)≤y := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,ht⟩ := Finset.card_pos.mp h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hb,hc⟩ := (show a∈friables N y ∧ b∈friables N y ∧ c∈friables N y by
      simpa only [Finset.mem_product] using hm)
    refine ⟨a,b,c,he,?_⟩
    intro u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp hb).2
    · exact (Finset.mem_filter.mp hc).2
  · rintro ⟨a,b,c,he,hs⟩
    refine Finset.card_pos.mpr ⟨(a,b,c), Finset.mem_filter.mpr ⟨?_,he⟩⟩
    simp only [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs a (by simp)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs b (by simp)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs c (by simp)⟩⟩

/-- The specialized count is Ψ(N,y)^3/N times an archimedean factor,
an arithmetic singular factor, and an additive o(1) error. This proof
extracts the triple even when the two factors vary with N. -/
theorem threeLogSmooth_of_representation_formula (κ : ℕ) (arch arith err : ℕ → ℝ)
    (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (lo : ∀ᶠ n in atTop, A≤arch n ∧ B≤arith n)
    (he : Tendsto err atTop (𝓝 0))
    (hcount : ∀ᶠ n : ℕ in atTop,
      let y := (log (n:ℝ))^κ
      ((smoothTriples n y).card:ℝ) =
        ((friables n y).card:ℝ)^3/(n:ℝ)*(arch n*arith n+err n)) :
    ∃ n₀, ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀ := by
  have he' : ∀ᶠ n in atTop, -(A*B)<err n :=
    he.eventually_const_lt (by linarith [mul_pos hA hB])
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℕ),lo,he',hcount] with n hn hl heq hc
  let y := (log (n:ℝ))^κ
  have hscale : 0<((friables n y).card:ℝ)^3/(n:ℝ) :=
    div_pos (pow_pos (by exact_mod_cast friable_count_pos hn y) 3) (by exact_mod_cast hn)
  have hprod := mul_le_mul hl.1 hl.2 hB.le (hA.trans_le hl.1).le
  have hpos : 0<((smoothTriples n y).card:ℝ) := hc ▸ mul_pos hscale (by linarith)
  exact (positive_triples_iff n y).mp (by exact_mod_cast hpos)

end
end Patience.Sharp
