module
public import Patience.ButsonMajorTZMeanSquare
public import Patience.ButsonMajorTZPrimeMass

/-! # Actual prime cutoff consumer for the pre-sifted mean square -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory
noncomputable section

/-- The finite actual prime set of the detector cutoff. -/
def smoothGallagherPrimeWindow (P u : ℝ) : Finset ℕ :=
  (saddlePrimes u).filter (fun (p : ℕ) => P<(p:ℝ))

/-- The actual weighted source polynomial on `P<p≤u`. -/
def smoothGallagherPrimeDirichlet (χ : ℕ→ℂ) (P u t : ℝ) : ℂ :=
  smoothGallagherDirichlet (smoothGallagherPrimeWindow P u)
    (fun p => ((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p) t

/-- The actual prime mean square has the required single log gain
from the discrete estimate. The offset is harmless whenever its
product with max(T,3) lies below the lower prime cutoff. -/
theorem smoothGallagher_prime_mean_square_of_window {L A B T P u : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B) (hT : 0≤T) (hu : 2≤u)
    (hPB : B*max T 3≤P) (χ : ℕ→ℂ)
    (hWindow : ∀ U V : ℝ, 0≤U → U≤V → ∀ c : ℕ→ℂ,
      L*‖∑ p∈(smoothGallagherPrimeWindow P u).filter (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V),
        c p*χ p‖^2≤
        A*(V-U+B)*∑ p∈(smoothGallagherPrimeWindow P u).filter
          (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V), ‖c p‖^2) :
    L*(∫ t in Icc (-T) T, ‖smoothGallagherPrimeDirichlet χ P u t‖^2)≤
      ((128*Real.pi)*A*Real.log 4)*Real.log u*(1+Real.log u) := by
  let S := smoothGallagherPrimeWindow P u
  let a (p : ℕ) : ℂ := (Real.log (p:ℝ)/(p:ℝ):ℝ)
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ P<(p:ℝ) :=
    ⟨(mem_saddlePrimes.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hMean := smoothGallagher_mean_square_of_window hL hA hB hT S
    (fun p hp => (hS p hp).1.pos) a χ hWindow
  have hBound :
      (∑ p∈S, ‖a p‖^2*((p:ℝ)+B*max T 3)) ≤
        2*(∑ p∈saddlePrimes u, (Real.log (p:ℝ))^2/(p:ℝ)) := by
    calc
      _ ≤ ∑ p∈S, 2*((Real.log (p:ℝ))^2/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpP,hpC⟩ := hS p hp
        have hp₀ : (0:ℝ)<p := by exact_mod_cast hpP.pos
        have hp₁ : (1:ℝ)≤p := by exact_mod_cast hpP.one_le
        have hLp := Real.log_nonneg hp₁
        have hP : (p:ℝ)+B*max T 3≤2*(p:ℝ) := by linarith
        have h := mul_le_mul_of_nonneg_left hP (sq_nonneg ‖a p‖)
        apply h.trans_eq
        have ha : ‖a p‖=Real.log (p:ℝ)/(p:ℝ) := by
          unfold a
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hLp hp₀.le)]
        rw [ha]
        field_simp
      _ ≤ ∑ p∈saddlePrimes u, 2*((Real.log (p:ℝ))^2/(p:ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        positivity
      _ = _ := by rw [mul_sum]
  exact hMean.trans ((mul_le_mul_of_nonneg_left
    (hBound.trans (mul_le_mul_of_nonneg_left (smoothGallagher_prime_log_square_mass hu) (by norm_num)))
    (by positivity)).trans_eq (by ring))

/-- Exact integer indexing of the prime cutoff in logarithmic coordinates. -/
theorem smoothGallagher_prime_window_exp (a x : ℝ) :
    smoothGallagherPrimeWindow (Real.exp a) (Real.exp x)=
      (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime := by
  ext p
  simp only [smoothGallagherPrimeWindow,mem_filter,mem_saddlePrimes,Finset.mem_Ioc,
    Nat.floor_lt (Real.exp_pos a).le,Nat.le_floor_iff (Real.exp_pos x).le]
  tauto

/-- The mean-square bound in the same log cutoff coordinate as the
finite Abel zero detector. In the proof of TZ §5 this is the change
from `du/u` to `dx`. -/
theorem smoothGallagher_prime_mean_square_exp_of_window {L A B T a x : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B) (hT : 0≤T) (hx : Real.log 2≤x)
    (hOffset : B*max T 3≤Real.exp a) (χ : ℕ→ℂ)
    (hWindow : ∀ U V : ℝ, 0≤U → U≤V → ∀ c : ℕ→ℂ,
      L*‖∑ p∈((Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime).filter
        (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V), c p*χ p‖^2≤
        A*(V-U+B)*∑ p∈((Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V), ‖c p‖^2) :
    L*(∫ t in Icc (-T) T, ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2)≤
      ((128*Real.pi)*A*Real.log 4)*x*(1+x) := by
  have hX : 2≤Real.exp x := by
    have h := Real.exp_le_exp.mpr hx
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have h := smoothGallagher_prime_mean_square_of_window hL hA hB hT hX hOffset χ
    (by simpa only [smoothGallagher_prime_window_exp] using hWindow)
  simpa only [Real.log_exp] using h

end
end Patience.Sharp
end
