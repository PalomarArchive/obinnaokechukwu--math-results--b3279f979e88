module
public import Patience.ButsonModulusCharacter
public import Patience.ButsonLocalConductorSum

/-! # The published all-modulus weighted wave and S(q)

The definitions and multiplication law appear between A.2 and A.3.
The phase at −N is transported along with the cubed wave. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

def smoothModulusWave (q : ℕ) [NeZero q] (α y : ℝ) (a : ZMod q) : ℂ :=
  ∑ b : ZMod q, (smoothModulusWeight q α y b : ℂ) * ZMod.stdAddChar (a*b)

theorem smoothModulusWave_mul {q r : ℕ} (h : q.Coprime r)
    [NeZero q] [NeZero r] [NeZero (q*r)] (α y : ℝ) (a : ZMod q) (b : ZMod r) :
    smoothModulusWave (q*r) α y (smoothFrequencyCRT h (a,b)) =
      smoothModulusWave q α y a * smoothModulusWave r α y b := by
  classical
  unfold smoothModulusWave
  simp_rw [smoothModulusWeight_mul h,smoothFrequencyCRT_character h,Complex.ofReal_mul]
  let cr := (ZMod.chineseRemainder h)
  let f (x : ZMod q × ZMod r) := (smoothModulusWeight q α y x.1 : ℂ) *
    (smoothModulusWeight r α y x.2 : ℂ) *
      (ZMod.stdAddChar (a*x.1)*ZMod.stdAddChar (b*x.2))
  change (∑ z, f (cr.toEquiv z)) = _
  rw [cr.toEquiv.sum_comp f, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  dsimp [f]
  ring

def smoothModulusFrequencyTerm (q N : ℕ) [NeZero q]
    (α y : ℝ) (a : ZMod q) : ℂ :=
  ZMod.stdAddChar (a * (-(N:ZMod q))) * (smoothModulusWave q α y a)^3

theorem smoothModulusFrequencyTerm_mul {q r : ℕ} (h : q.Coprime r)
    [NeZero q] [NeZero r] [NeZero (q*r)] (N : ℕ) (α y : ℝ)
    (a : ZMod q) (b : ZMod r) :
    smoothModulusFrequencyTerm (q*r) N α y (smoothFrequencyCRT h (a,b)) =
      smoothModulusFrequencyTerm q N α y a * smoothModulusFrequencyTerm r N α y b := by
  unfold smoothModulusFrequencyTerm
  rw [smoothModulusWave_mul h,smoothFrequencyCRT_character h,map_neg,map_natCast]
  change ZMod.stdAddChar (a * (-(N:ZMod q))) *
    ZMod.stdAddChar (b * (-(N:ZMod r))) *
    (smoothModulusWave q α y a * smoothModulusWave r α y b)^3 = _
  ring

/-- The source S(q) for positive q; zero is assigned the value zero for
the usual natural-indexed multiplicative sequence. -/
def smoothModulusConductor (q N : ℕ) (α y : ℝ) : ℂ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ a : ZMod q, if IsUnit a then smoothModulusFrequencyTerm q N α y a else 0

theorem smoothModulusConductor_mul {q r : ℕ} (h : q.Coprime r)
    (N : ℕ) (α y : ℝ) :
    smoothModulusConductor (q*r) N α y =
      smoothModulusConductor q N α y * smoothModulusConductor r N α y := by
  classical
  by_cases hq : q=0
  · simp [smoothModulusConductor,hq]
  by_cases hr : r=0
  · simp [smoothModulusConductor,hr]
  let _ : NeZero q := ⟨hq⟩
  let _ : NeZero r := ⟨hr⟩
  let _ : NeZero (q*r) := ⟨mul_ne_zero hq hr⟩
  simp only [smoothModulusConductor, dite_eq_right hq, dite_eq_right hr,
    dite_eq_right (mul_ne_zero hq hr)]
  rw [← (smoothFrequencyCRT h).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [smoothFrequencyCRT_isUnit h,smoothModulusFrequencyTerm_mul h]
  by_cases ha : IsUnit a <;> by_cases hb : IsUnit b <;> simp [ha,hb]

theorem smoothModulusWave_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ)
    [NeZero (p^m)] (α y : ℝ) (a : ZMod (p^m)) :
    smoothModulusWave (p^m) α y a = localSmoothWave p m α y a := by
  simp only [smoothModulusWave,localSmoothWave,smoothModulusWeight_prime_pow hp]

theorem smoothModulusConductor_one (N : ℕ) (α y : ℝ) :
    smoothModulusConductor 1 N α y = 1 := by
  classical
  have hz (a : ZMod 1) : a=0 := Subsingleton.elim _ _
  have hu (a : ZMod 1) : IsUnit a := by
    rw [show a=1 from Subsingleton.elim _ _]
    exact isUnit_one
  simp only [smoothModulusConductor, Nat.one_ne_zero,dite_false,hu,ite_true,
    smoothModulusFrequencyTerm,smoothModulusWave,smoothModulusWeight_one,
    Complex.ofReal_one,hz,AddChar.map_zero_eq_one,one_mul,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_one,one_pow]

theorem smoothModulusConductor_prime_pow {p : ℕ} (hp : p.Prime) (m N : ℕ) (α y : ℝ) :
    smoothModulusConductor (p^m) N α y = localConductorTerm p m N hp α y := by
  classical
  by_cases hm : m=0
  · simp [hm,smoothModulusConductor_one,localConductorTerm]
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [smoothModulusConductor,dite_eq_right (pow_ne_zero _ hp.ne_zero),
    localConductorTerm,ite_eq_right hm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have hunit : IsUnit a ↔ ¬ p ∣ a.val := by
    rw [← ZMod.natCast_zmod_val a,ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hm), Nat.coprime_comm,hp.coprime_iff_not_dvd]
    simp
  simp only [hunit,smoothModulusFrequencyTerm,localFrequencyTerm,smoothModulusWave_prime_pow hp]

end
end Patience.Sharp
