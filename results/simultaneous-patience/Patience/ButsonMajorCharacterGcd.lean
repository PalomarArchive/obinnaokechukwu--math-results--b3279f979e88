module
public import Patience.ButsonMajorCharacterFinite
public import Patience.ButsonMinorPointFactorSum
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # The literal friable gcd strata of Drappeau–Shao §4.1 -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The source cutoff on all prime factors of the divisor. -/
def smoothDivisorAdmissible (y : ℝ) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣d → (p:ℝ)≤y

instance (y : ℝ) : DecidablePred (smoothDivisorAdmissible y) := Classical.decPred _

/-- Weighted friable character sum for the slow real phase. At zero
offset this is the literal source twisted Ψ(x,y;χ). -/
def smoothMajorTwistedFriable (x y δ : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ n ∈ friables ⌊x⌋₊ y, χ (n:ZMod m)*smoothCircleChar ((n:ℝ)*δ)

private theorem smooth_major_gcd_mul {d q : ℕ} (hd : d∣q) (n : ℕ) :
    Nat.gcd (d*n) q = d*Nat.gcd n (q/d) := by
  have hq : d*(q/d)=q := by simpa [mul_comm] using Nat.div_mul_cancel hd
  calc
    _ = Nat.gcd (d*n) (d*(q/d)) := congrArg (Nat.gcd (d*n)) hq.symm
    _ = _ := by rw [Nat.gcd_mul_left]

private theorem smooth_major_gcd_fiber {x y : ℝ} {d q n : ℕ} (hd : 0<d) (hdq : d∣q)
    (hs : smoothDivisorAdmissible y d) :
    d*n∈(friables ⌊x⌋₊ y).filter (fun z => Nat.gcd z q=d) ↔
      n∈(friables ⌊x/(d:ℝ)⌋₊ y).filter (fun z => z.Coprime (q/d)) := by
  rw [Finset.mem_filter,Finset.mem_filter,mem_friables_iff,mem_friables_iff,
    Nat.floor_div_natCast,smooth_major_gcd_mul hdq]
  have hf : d*n≤⌊x⌋₊ ↔ n≤⌊x⌋₊/d := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm]
  constructor
  · rintro ⟨⟨hX,hN,hS⟩,hG⟩
    have hG' : d*Nat.gcd n (q/d)=d*1 := hG.trans (mul_one d).symm
    exact ⟨⟨hf.mp hX,Nat.pos_of_ne_zero (right_ne_zero_of_mul hN.ne'),fun p hp hpn =>
      hS p hp (dvd_mul_of_dvd_right hpn _)⟩,Nat.eq_of_mul_eq_mul_left hd hG'⟩
  · rintro ⟨⟨hX,hN,hS⟩,hG⟩
    exact ⟨⟨hf.mpr hX,Nat.mul_pos hd hN,fun p hp hpn =>
      ((Nat.Prime.dvd_mul hp).mp hpn).elim (hs p hp) (hS p hp)⟩,
      by rw [show Nat.gcd n (q/d)=1 from hG,mul_one]⟩

/-- Genuine reindexing by n=d·m in the exact gcd fiber, on the actual
real cutoff. The slow phase may be any function of the original n. -/
theorem smoothMajor_gcd_fiber_sum {x y : ℝ} {d q : ℕ} (hd : 0<d) (hdq : d∣q)
    (hs : smoothDivisorAdmissible y d) {A : Type*} [AddCommMonoid A] (w : ℕ → A) :
    (∑ n ∈ (friables ⌊x⌋₊ y).filter (fun z => Nat.gcd z q=d), w n) =
      ∑ n ∈ (friables ⌊x/(d:ℝ)⌋₊ y).filter (fun z => z.Coprime (q/d)), w (d*n) := by
  classical
  symm
  apply Finset.sum_bij (fun n _ => d*n)
  · intro n hn
    exact (smooth_major_gcd_fiber hd hdq hs).mpr hn
  · intro m hm n hn h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    have hdn : d∣n := by
      rw [← (Finset.mem_filter.mp hn).2]
      exact Nat.gcd_dvd_left n q
    obtain ⟨m,hm⟩ := hdn
    exact ⟨m,(smooth_major_gcd_fiber hd hdq hs).mp (hm ▸ hn),hm.symm⟩
  · intro n _
    rfl

/-- The exact partition by smooth gcd divisors, prior to character
orthogonality. Nonfriable divisors contribute no terms. -/
theorem smoothMajor_gcd_partition {x y : ℝ} {q : ℕ} (hq : q≠0) {A : Type*}
    [AddCommMonoid A] (w : ℕ → A) :
    (∑ n ∈ friables ⌊x⌋₊ y, w n) =
      ∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y),
        ∑ n ∈ (friables ⌊x/(d:ℝ)⌋₊ y).filter (fun z => z.Coprime (q/d)), w (d*n) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun n => Nat.gcd n q)
    (t:=q.divisors.filter (smoothDivisorAdmissible y)) (f:=w)]
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
    exact smoothMajor_gcd_fiber_sum (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd) hs w
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q,hq⟩,?_⟩
    intro p hp hpd
    exact (mem_friables_iff.mp hn).2.2 p hp (hpd.trans (Nat.gcd_dvd_left n q))

end
end Patience.Sharp
