module
public import Patience.ButsonMajorCharacterWave

/-! # The genuine principal term in Drappeau–Shao (4.1) -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem sum_moebius_coprime (m n : ℕ) (hm : m≠0) :
    (∑ d ∈ m.divisors.filter (fun d => d∣n), (ArithmeticFunction.moebius d:ℂ)) =
      if n.Coprime m then 1 else 0 := by
  have he : m.divisors.filter (fun d => d∣n)=(Nat.gcd n m).divisors := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors]
    have hg : Nat.gcd n m≠0 := (Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hm)).ne'
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2 h.1.1,hg⟩,fun h =>
      ⟨⟨h.1.trans (Nat.gcd_dvd_right n m),hm⟩,h.1.trans (Nat.gcd_dvd_left n m)⟩⟩
  rw [he]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd n m))
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply,Nat.Coprime] using h

private theorem sum_smooth_divisor_fiber {x y : ℝ} {d : ℕ} (hd : 0<d)
    (hs : smoothDivisorAdmissible y d) (w : ℕ → ℂ) :
    (∑ n ∈ (friables ⌊x⌋₊ y).filter (fun n => d∣n), w n) =
      ∑ n ∈ friables ⌊x/(d:ℝ)⌋₊ y, w (d*n) := by
  classical
  have hm (n : ℕ) : d*n∈(friables ⌊x⌋₊ y).filter (fun n => d∣n) ↔
      n∈friables ⌊x/(d:ℝ)⌋₊ y := by
    rw [Finset.mem_filter,mem_friables_iff,mem_friables_iff,Nat.floor_div_natCast,
      and_iff_left (dvd_mul_right d n)]
    have hX : d*n≤⌊x⌋₊ ↔ n≤⌊x⌋₊/d := by rw [Nat.le_div_iff_mul_le hd,mul_comm]
    constructor
    · rintro ⟨hXn,hn,ht⟩
      exact ⟨hX.mp hXn,Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne'),fun p hp hpd =>
        ht p hp (dvd_mul_of_dvd_right hpd _)⟩
    · rintro ⟨hXn,hn,ht⟩
      exact ⟨hX.mpr hXn,Nat.mul_pos hd hn,fun p hp hpd => ((Nat.Prime.dvd_mul hp).mp hpd).elim
        (hs p hp) (ht p hp)⟩
  symm
  apply Finset.sum_bij (fun n _ => d*n)
  · exact fun n hn => (hm n).mpr hn
  · exact fun m _ n _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hn).2
    exact ⟨k,(hm k).mp (hk ▸ hn),hk.symm⟩
  · intro n _
    rfl

/-- Exact removal of the principal character's coprimality by Möbius
inversion. Divisors outside the actual friable cutoff contribute zero. -/
theorem smoothMajorTwistedFriable_principal (x y δ : ℝ) (m : ℕ) [NeZero m] :
    smoothMajorTwistedFriable x y δ m 1 =
      ∑ d ∈ m.divisors.filter (smoothDivisorAdmissible y),
        (ArithmeticFunction.moebius d:ℂ)*smoothCircleWave ⌊x/(d:ℝ)⌋₊ y ((d:ℝ)*δ) := by
  classical
  have hc (n : ℕ) : (1 : DirichletCharacter ℂ m) (n:ZMod m) =
      if n.Coprime m then 1 else 0 := by
    by_cases hn : n.Coprime m
    · rw [ite_eq_left hn]
      exact MulChar.one_apply (by simpa only [ZMod.isUnit_iff_coprime] using hn)
    · rw [ite_eq_right hn]
      exact MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hn)
  unfold smoothMajorTwistedFriable smoothCircleWave
  simp_rw [hc,← sum_moebius_coprime _ _ (NeZero.ne m),Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  by_cases hs : smoothDivisorAdmissible y d
  · rw [ite_eq_left hs,sum_smooth_divisor_fiber (Nat.pos_of_mem_divisors hd) hs]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    push_cast
    ring
  · rw [ite_eq_right hs]
    have he : (friables ⌊x⌋₊ y).filter (fun n => d∣n)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn,hdn⟩
      exact hs (fun p hp hpd => (mem_friables_iff.mp hn).2.2 p hp (hpd.trans hdn))
    rw [he,Finset.sum_empty,mul_zero]

/-- The principal term (4.1), with its Gauss sum written over units of
the reduced modulus and the Möbius divisor exposed. -/
def smoothMajorSourcePrincipal (x y δ : ℝ) (q a : ℕ) : ℂ :=
  ∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y),
    let m := q/d
    if hm : m=0 then 0 else
      letI : NeZero m := ⟨hm⟩
      (m.totient:ℂ)⁻¹ * smoothDirichletGauss m (a:ZMod m) 1 *
        ∑ r ∈ m.divisors.filter (smoothDivisorAdmissible y),
          (ArithmeticFunction.moebius r:ℂ) *
            smoothCircleWave ⌊x/(d*r:ℕ)⌋₊ y (((d*r:ℕ):ℝ)*δ)

theorem smoothMajorPrincipalBlocks_eq_source (x y δ : ℝ) (q a : ℕ) :
    (∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y), smoothMajorPrincipalBlock x y δ q a d) =
      smoothMajorSourcePrincipal x y δ q a := by
  unfold smoothMajorSourcePrincipal
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [smoothMajorPrincipalBlock]
  split_ifs with hm
  · rfl
  · let _ : NeZero (q / d) := ⟨hm⟩
    rw [smoothMajorTwistedFriable_principal]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [div_div,Nat.cast_mul,mul_assoc]
    congr 2
    ring

/-- Exact §4.1 decomposition into the principal term (4.1) and actual nonprincipal
terms. The latter are not asserted small by this identity. -/
theorem smoothMajorCharacterWave_split (x y δ : ℝ) (q a : ℕ) (hq : 0<q) :
    smoothCircleWave ⌊x⌋₊ y ((a:ℝ)/q+δ) = smoothMajorSourcePrincipal x y δ q a +
      ∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y), smoothMajorNonprincipalBlock x y δ q a d := by
  rw [smoothMajorCharacterWave_eq x y δ q a hq]
  simp_rw [smoothMajorCharacterBlock_split]
  rw [Finset.sum_add_distrib,smoothMajorPrincipalBlocks_eq_source]

end
end Patience.Sharp
