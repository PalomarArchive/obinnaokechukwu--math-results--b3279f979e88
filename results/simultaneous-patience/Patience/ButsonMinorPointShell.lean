module
public import Patience.ButsonMinorPointBilinear
public import Patience.ButsonMinorPointRankin

/-! # One actual dyadic left shell of the Harper §3 wave

The original cutoff conditions are kept as filters. After applying
Cauchy–Schwarz, remove the greatest prime p of the left factor and
complete the quotient interval. This membership/completion step is
separate from upper bounds on friable pairs in each completed interval. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The actual left-factor slice U<m≤2U of the first-crossing split. -/
def minorShellLeft (X : ℕ) (y T U : ℝ) : Finset ℕ := by
  classical
  exact (friables X y).filter (fun m : ℕ =>
    U<(m:ℝ) ∧ (m:ℝ)≤2*U ∧ T<(m:ℝ) ∧ ((m/m.maxPrimeFac:ℕ):ℝ)≤T)

/-- The right-factor candidates from Harper's completed interval:
n≤X/U, y-friable, and smallest prime at least the chosen p. -/
def minorShellRight (X : ℕ) (y U : ℝ) (p : ℕ) : Finset ℕ := by
  classical
  exact (friables X y).filter (fun n : ℕ =>
    (n:ℝ)≤(X:ℝ)/U ∧ ∀ q : ℕ, q.Prime → q∣n → p≤q)

/-- Actual contribution of the given dyadic shell to the ordered sum. -/
def minorShellWave (X : ℕ) (y B T U θ : ℝ) : ℂ := by
  classical
  exact ∑ w ∈ (minorOrderedPairs X y B T).filter
      (fun w => U<(w.1:ℝ) ∧ (w.1:ℝ)≤2*U),
    smoothCircleChar ((w.1:ℝ)*(w.2:ℝ)*θ)

private theorem shell_prime_mul (m : ℕ) : m.maxPrimeFac*(m/m.maxPrimeFac)=m := by
  rw [Nat.mul_comm,Nat.div_mul_cancel Nat.maxPrimeFac_dvd]

/-- Convert the shell into actual rows with p=largest prime and m'
its quotient. The right-factor window used in the completed sum is
automatic from the original product cutoff. -/
theorem minorShellWave_eq_rows (X : ℕ) (y B T U θ : ℝ) (hU : 0<U) :
    minorShellWave X y B T U θ =
      ∑ m ∈ minorShellLeft X y T U,
        minorBilinearRow (minorShellRight X y U m.maxPrimeFac)
          X m.maxPrimeFac (m/m.maxPrimeFac) B θ := by
  classical
  simp only [minorShellWave,minorOrderedPairs,Finset.sum_filter,Finset.sum_product,
    minorShellLeft,minorBilinearRow]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [minorShellRight,Finset.sum_filter]
  by_cases h : U<(m:ℝ) ∧ (m:ℝ)≤2*U ∧ T<(m:ℝ) ∧ ((m/m.maxPrimeFac:ℕ):ℝ)≤T
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0<n := (mem_friables_iff.mp hn).2.1
    have hsplit := shell_prime_mul m
    simp only [minorRowAllowed,hsplit]
    by_cases hmax : m*n≤X
    · have hupper : (n:ℝ)≤(X:ℝ)/U := by
        apply (le_div_iff₀ hU).2
        calc
          _ ≤ (n:ℝ)*m := mul_le_mul_of_nonneg_left h.1.le (by positivity)
          _ = ((m*n:ℕ):ℝ) := by push_cast; ring
          _ ≤ _ := by exact_mod_cast hmax
      by_cases hB : B≤(m:ℝ)*(n:ℝ)
      · simp [hB,hmax,hupper,orderedFactorAt,hn0,h.1,h.2.1,h.2.2.1,h.2.2.2,Nat.cast_mul]
      · simp [hB]
    · simp [hmax]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro n hn
    split_ifs with hmn hband
    · have ho := hmn.2.2
      exact (h ⟨hband.1,hband.2,ho.2.1,ho.2.2.1⟩).elim
    · rfl
    · rfl

/-- Exact shell card bound: every left owner is a genuine y-friable
number at most 2U. -/
theorem minorShellLeft_card_le (X : ℕ) (y T U : ℝ) :
    ((minorShellLeft X y T U).card:ℝ) ≤ friableCountReal (2*U) y := by
  classical
  unfold friableCountReal
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro m hm
  have ⟨hs,_,hu,_,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,hm0,hmy⟩ := mem_friables_iff.mp hs
  exact mem_friables_iff.mpr ⟨(Nat.le_floor_iff' hm0.ne').mpr hu,hm0,hmy⟩

/-- Harper's first Cauchy–Schwarz step for the actual shell waveform,
with the original distinct left-owner count bounded by Ψ(2U,y). -/
theorem minorShellWave_cauchy (X : ℕ) (y B T U θ : ℝ) (hU : 0<U) :
    ‖minorShellWave X y B T U θ‖^2 ≤ friableCountReal (2*U) y *
      ∑ m ∈ minorShellLeft X y T U,
        ‖minorBilinearRow (minorShellRight X y U m.maxPrimeFac)
          X m.maxPrimeFac (m/m.maxPrimeFac) B θ‖^2 := by
  let S := minorShellLeft X y T U
  let f (m : ℕ) := minorBilinearRow (minorShellRight X y U m.maxPrimeFac)
    X m.maxPrimeFac (m/m.maxPrimeFac) B θ
  rw [minorShellWave_eq_rows X y B T U θ hU]
  change ‖∑ m ∈ S, f m‖^2 ≤ _
  calc
    _ ≤ (∑ m ∈ S, ‖f m‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card:ℝ) * ∑ m ∈ S, ‖f m‖^2 := by
      simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun m => ‖f m‖))
    _ ≤ _ := mul_le_mul_of_nonneg_right (minorShellLeft_card_le X y T U)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The completed quotient interval after extracting the greatest
prime, including the source's m/p≤T bound. -/
def minorShellBox (T U : ℝ) (p : ℕ) : Finset ℕ :=
  Finset.Ico (⌊U/(p:ℝ)⌋₊+1) (⌊min (2*U/(p:ℝ)) T⌋₊+1)

private def shellOwner (m : ℕ) : ℕ × ℕ :=
  (m.maxPrimeFac,m/m.maxPrimeFac)

/-- Completing the left quotient interval preserves the squared
upper bound because the extra completed summands are nonnegative. -/
theorem minorShell_square_le_completed (X : ℕ) (y B T U θ : ℝ)
    (hT : 1≤T) (hU : 0<U) :
    (∑ m ∈ minorShellLeft X y T U,
        ‖minorBilinearRow (minorShellRight X y U m.maxPrimeFac)
          X m.maxPrimeFac (m/m.maxPrimeFac) B θ‖^2) ≤
      ∑ p ∈ saddlePrimes y, ∑ m ∈ minorShellBox T U p,
        ‖minorBilinearRow (minorShellRight X y U p) X p m B θ‖^2 := by
  classical
  let R := minorShellLeft X y T U
  let P := (saddlePrimes y).biUnion (fun p =>
    (minorShellBox T U p).image (p, ·))
  let g (w : ℕ×ℕ) := ‖minorBilinearRow (minorShellRight X y U w.1) X w.1 w.2 B θ‖^2
  have hinj : Set.InjOn shellOwner R := by
    intro m _ n _ h
    simpa only [shellOwner,shell_prime_mul] using congrArg (fun w : ℕ×ℕ => w.1*w.2) h
  have hsub : R.image shellOwner ⊆ P := by
    intro w hw
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hmy,hu₁,hu₂,hmT,hdiv⟩ := Finset.mem_filter.mp hm
    have hm1 : 1<m := by exact_mod_cast hT.trans_lt hmT
    have hprime := Nat.prime_maxPrimeFac_of_one_lt hm1
    let p := m.maxPrimeFac
    let a := m/m.maxPrimeFac
    have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
    have hm0 : (p:ℝ)*(a:ℝ)=m := by exact_mod_cast shell_prime_mul m
    have hpa : p∈saddlePrimes y :=
      mem_saddlePrimes.mpr ⟨hprime,(mem_friables_iff.mp hmy).2.2 p hprime Nat.maxPrimeFac_dvd⟩
    refine Finset.mem_biUnion.mpr ⟨p,hpa,Finset.mem_image.mpr ⟨a,?_ ,rfl⟩⟩
    have ha₁ : U/(p:ℝ)<a := (div_lt_iff₀ hp0).2 (by rwa [mul_comm,hm0])
    have ha₂ : (a:ℝ)≤2*U/(p:ℝ) := (le_div_iff₀ hp0).2 (by rwa [mul_comm,hm0])
    change a∈minorShellBox T U p
    simp only [minorShellBox,Finset.mem_Ico,Nat.lt_succ_iff]
    refine ⟨(Nat.floor_lt (div_nonneg hU.le hp0.le)).mpr ha₁,?_⟩
    exact Nat.le_floor (le_min ha₂ hdiv)
  have hcompletion :
      (∑ m ∈ R,g (shellOwner m)) ≤ ∑ w ∈ P,g w :=
    Finset.sum_le_sum_of_injOn shellOwner hinj hsub (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  rw [show (∑ w ∈ P,g w) = ∑ p ∈ saddlePrimes y,∑ m ∈ minorShellBox T U p,g (p,m) by
    unfold P
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_image]
      intro a _ b _ he
      exact (Prod.mk.inj he).2
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro w hwa hwb
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hwa
      obtain ⟨n,_,he⟩ := Finset.mem_image.mp hwb
      exact hab (Prod.mk.inj he).1.symm] at hcompletion
  exact hcompletion

/-- The actual dyadic shell is controlled by the source paired
geometric majorant with the literal completed quotient width. This
is before the arithmetic pair sums in Harper's equation (3.1). -/
theorem minorShellWave_sq_le_pair_sum (X : ℕ) (y B T U θ : ℝ)
    (hT : 1≤T) (hU : 0<U) :
    ‖minorShellWave X y B T U θ‖^2 ≤ friableCountReal (2*U) y *
      ∑ p ∈ saddlePrimes y,
        ∑ n₁ ∈ minorShellRight X y U p, ∑ n₂ ∈ minorShellRight X y U p,
          minorGeometricCap
            ((⌊min (2*U/(p:ℝ)) T⌋₊+1)-(⌊U/(p:ℝ)⌋₊+1))
            (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ) := by
  have hPsi : 0≤friableCountReal (2*U) y := by unfold friableCountReal; positivity
  refine (minorShellWave_cauchy X y B T U θ hU).trans
    (mul_le_mul_of_nonneg_left ((minorShell_square_le_completed X y B T U θ hT hU).trans ?_) hPsi)
  apply Finset.sum_le_sum
  intro p hp
  have hP := (mem_saddlePrimes.mp hp).1.pos
  apply minorBilinear_square_le_pair_cap _ X _ _ p B θ hP
  intro n hn
  classical
  exact (mem_friables_iff.mp (Finset.mem_filter.mp hn).1).2.1

end
end Patience.Sharp
