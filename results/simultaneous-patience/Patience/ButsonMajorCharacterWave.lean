module
public import Patience.ButsonMajorCharacterGcd

/-! # Exact source character expansion of the actual degree-one wave -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem smoothCircleChar_residue (m : ℕ) [NeZero m] (a n : ℕ) :
    smoothCircleChar ((n:ℝ)*((a:ℝ)/m)) = ZMod.stdAddChar ((a:ZMod m)*(n:ZMod m)) := by
  rw [← Nat.cast_mul]
  have h : ((a*n:ℕ):ZMod m) = (((a*n:ℕ):ℤ):ZMod m) := by simp
  rw [h,ZMod.stdAddChar_coe]
  unfold smoothCircleChar
  congr 1
  push_cast
  ring

/-- The contribution of every Dirichlet character at the given source
gcd divisor; the zero reduced modulus is merely totalized by zero. -/
def smoothMajorCharacterBlock (x y δ : ℝ) (q a d : ℕ) : ℂ :=
  let m := q/d
  if hm : m=0 then 0 else
    letI : NeZero m := ⟨hm⟩
    (m.totient:ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ m, smoothDirichletGauss m (a:ZMod m) χ *
        smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) m χ

/-- Drappeau–Shao §4.1, exact gcd/character expansion for degree one.
The slow phase is retained, hence δ=0 recovers the source's initial
twisted count and arbitrary δ uses the same exact character blocks. -/
theorem smoothMajorCharacterWave_eq (x y δ : ℝ) (q a : ℕ) (hq : 0<q) :
    smoothCircleWave ⌊x⌋₊ y ((a:ℝ)/q+δ) =
      ∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y),
        smoothMajorCharacterBlock x y δ q a d := by
  classical
  unfold smoothCircleWave
  rw [smoothMajor_gcd_partition hq.ne']
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hdq := Nat.dvd_of_mem_divisors hd
  let m := q/d
  have hmd : d*m=q := by simpa [m,mul_comm] using Nat.div_mul_cancel hdq
  have hm : 0<m := Nat.pos_of_ne_zero (fun hn => hq.ne' (by simpa [hn] using hmd.symm))
  let _ : NeZero m := ⟨hm.ne'⟩
  have hphase (n : ℕ) :
      smoothCircleChar (((d*n:ℕ):ℝ)*((a:ℝ)/q+δ)) =
        ZMod.stdAddChar ((a:ZMod m)*(n:ZMod m))*smoothCircleChar ((n:ℝ)*((d:ℝ)*δ)) := by
    have hq' : (d:ℝ)*(m:ℝ)=q := by exact_mod_cast hmd
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd₀.ne'
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have he : ((d*n:ℕ):ℝ)*((a:ℝ)/q+δ) =
        (n:ℝ)*((a:ℝ)/m)+(n:ℝ)*((d:ℝ)*δ) := by
      rw [← hq']
      push_cast
      field_simp
    rw [he]
    have hadd (v w : ℝ) : smoothCircleChar (v+w) = smoothCircleChar v * smoothCircleChar w := by
      simp only [smoothCircleChar,Complex.ofReal_add,mul_add,Complex.exp_add]
    rw [hadd,smoothCircleChar_residue]
  simp_rw [hphase]
  change _ = (if h : m=0 then 0 else _)
  rw [dite_eq_right hm.ne']
  exact smoothDirichletGauss_sum_weighted m (a:ZMod m) _ _

/-- Source principal term before Möbius inversion. -/
def smoothMajorPrincipalBlock (x y δ : ℝ) (q a d : ℕ) : ℂ :=
  let m := q/d
  if hm : m=0 then 0 else
    letI : NeZero m := ⟨hm⟩
    (m.totient:ℂ)⁻¹ * smoothDirichletGauss m (a:ZMod m) 1 *
      smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) m 1

/-- Literal nonprincipal remainder, excluding exactly the trivial character. -/
def smoothMajorNonprincipalBlock (x y δ : ℝ) (q a d : ℕ) : ℂ := by
  classical
  exact let m := q/d
    if hm : m=0 then 0 else
      letI : NeZero m := ⟨hm⟩
      (m.totient:ℂ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
          smoothDirichletGauss m (a:ZMod m) χ *
            smoothMajorTwistedFriable (x/d) y ((d:ℝ)*δ) m χ

theorem smoothMajorCharacterBlock_split (x y δ : ℝ) (q a d : ℕ) :
    smoothMajorCharacterBlock x y δ q a d =
      smoothMajorPrincipalBlock x y δ q a d + smoothMajorNonprincipalBlock x y δ q a d := by
  classical
  dsimp only [smoothMajorCharacterBlock,smoothMajorPrincipalBlock,smoothMajorNonprincipalBlock]
  split_ifs with hm
  · simp
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
    ring

end
end Patience.Sharp
