module
public import Patience.PrimitiveSmallPrefixPrime
/-! # Counting distinct small primes and distinct binary codimensions -/
@[expose] public section
namespace Patience.Primitive
open Finset Rates
noncomputable section

def smallPrimes (h : ℕ) : Finset ℕ := (Icc 2 (h^6)).filter Nat.Prime

private theorem card_small_primes (h : ℕ) : (smallPrimes h).card≤h^6 := by
  apply (card_filter_le ..).trans
  rw [Nat.card_Icc]; omega

private theorem distinct_codims {h : ℕ} (hr : Room h) : Function.Injective (@codim h) := by
  intro a b he
  have ha := a.isLt; have hb := b.isLt
  obtain ⟨_,_,_,hs,_⟩ := stage_sizes hr
  apply Fin.ext
  dsimp [codim] at he
  omega

theorem small_cost_sum {h : ℕ} (hr : Room h) :
    (∑ p∈smallPrimes h, smallPrimeCost h p) < 1/1000 := by
  classical
  let D := (univ : Finset (Fin (binaryCount h))).image codim
  have hd : ∀ d∈D,65≤d := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact (binary_dimensions hr j).1
  have hp : ∀ p∈smallPrimes h,2≤p := fun p hm => (mem_Icc.mp (mem_filter.mp hm).1).1
  have H := small_prime_sum (smallPrimes h) D hp hd
  convert H using 1
  apply sum_congr rfl
  intro p _
  exact (sum_image (s:=univ) (g:=@codim h) (f:=fun d => ((11/10:ℝ)/p)^d)
    (fun _ _ _ _ he => distinct_codims hr he)).symm

theorem short_union_budget {h : ℕ} (hr : Room h) :
    (∑ p∈smallPrimes h,
      ((sparseCount h:ℝ)*((h:ℝ)⁻¹)^20+smallPrimeCost h p+(binaryCount h:ℝ)*binaryCut h) ) ≤
      1/1000+((h:ℝ)⁻¹)^13+((h:ℝ)⁻¹)^9 := by
  have hp : ((smallPrimes h).card:ℝ)≤(h:ℝ)^6 := by exact_mod_cast card_small_primes h
  have hs : (sparseCount h:ℝ)≤h := by exact_mod_cast Nat.sub_le h (turns h)
  have hb : (binaryCount h:ℝ)≤turns h := by exact_mod_cast Nat.sub_le (turns h) 64
  have h0 : (h:ℝ)≠0 := by exact_mod_cast (by have := hr.large; omega : h≠0)
  have hb0 : 0≤binaryCut h := by unfold binaryCut quarter; positivity
  have a : ((smallPrimes h).card:ℝ)*((sparseCount h:ℝ)*((h:ℝ)⁻¹)^20) ≤ ((h:ℝ)⁻¹)^13 := by
    calc _ ≤ (h:ℝ)^6*((h:ℝ)*((h:ℝ)⁻¹)^20) := by gcongr
         _ = _ := by field_simp
  have b : ((smallPrimes h).card:ℝ)*((binaryCount h:ℝ)*binaryCut h) ≤ ((h:ℝ)⁻¹)^9 := by
    calc _ ≤ (h:ℝ)^6*((turns h:ℝ)*binaryCut h) := by gcongr
         _ ≤ _ := by rw [←mul_assoc]; exact remaining_total hr
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [a,b,small_cost_sum hr]

end
end Patience.Primitive
end
