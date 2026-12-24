module
public import Patience.ButsonMinorMomentDivisorPower
public import Mathlib.Data.Int.Interval

/-! The zero frequency and negative frequencies in the published
truncated-divisor moment bound. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem signed_natAbs_sum (X : ℕ) (f : ℕ → ℝ) :
    (∑ n∈Icc (-(X:ℤ)) (X:ℤ), f n.natAbs) =
      f 0 + 2 * ∑ n∈Icc 1 X, f n := by
  classical
  let Z := Icc (-(X:ℤ)) (X:ℤ)
  let U := Icc (1:ℕ) X
  let P : ℕ ↪ ℤ := ⟨fun n => n, fun _ _ h => Int.ofNat.inj h⟩
  let M : ℕ ↪ ℤ := ⟨fun n => -(n:ℤ), fun _ _ h => Int.ofNat.inj (neg_inj.mp h)⟩
  have hp (k : ℕ) : P k = (k:ℤ) := rfl
  have hm (k : ℕ) : M k = -(k:ℤ) := rfl
  have hexp : Z = insert 0 (U.map P ∪ U.map M) := by
    ext n
    simp only [Z,U, mem_Icc, mem_insert,mem_union,mem_map,hp,hm]
    constructor
    · intro ⟨hmin,hmax⟩
      by_cases h : n=0
      · exact Or.inl h
      right
      cases n with
      | ofNat k =>
        change (k:ℤ) ≤ (X:ℤ) at hmax
        left
        refine ⟨k,⟨?_,by omega⟩,rfl⟩
        have hk : k≠0 := fun hh => h (by simp [hh])
        omega
      | negSucc k =>
        right
        refine ⟨k+1,⟨by omega,?_⟩,by omega⟩
        omega
    · rintro (rfl | ⟨k,⟨hk,hkX⟩,rfl⟩ | ⟨k,⟨hk,hkX⟩,rfl⟩) <;> omega
  have hz : (0:ℤ) ∉ U.map P ∪ U.map M := by
    simp only [U,mem_union,mem_map,mem_Icc,hp,hm,not_or]
    constructor <;> rintro ⟨n,hn,he⟩ <;> omega
  have hd : Disjoint (U.map P) (U.map M) := by
    rw [Finset.disjoint_left]
    simp only [U,mem_map,mem_Icc,hp,hm]
    rintro _ ⟨n,hn,rfl⟩ ⟨m,hm,h⟩
    omega
  change (∑ n∈Z, f n.natAbs) = f 0 + 2 * ∑ n∈U, f n
  rw [hexp,Finset.sum_insert hz,Finset.sum_union hd,Finset.sum_map,Finset.sum_map]
  simp only [hp,hm,Int.natAbs_zero,Int.natAbs_natCast,Int.natAbs_neg]
  ring

private theorem momentDivisors_zero (Q : ℕ) : (momentDivisors Q 0).card=Q := by
  simp [momentDivisors]

/-- The full signed-frequency divisor bound, including zero when its
actual contribution Q^B is at most the frequency scale X. -/
theorem momentDivisors_signed_power_bound {B : ℕ} (hB : 0<B) {η : ℝ} (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ Q X : ℕ, 0<Q → Q^B≤X →
      (∑ n∈Icc (-(X:ℤ)) (X:ℤ), ((momentDivisors Q n.natAbs).card:ℝ)^B)
        ≤ K*(X:ℝ)*(Q:ℝ)^η := by
  obtain ⟨C,hC,h⟩ := momentDivisors_power_bound hB hη
  refine ⟨1+2*C,by positivity,?_⟩
  intro Q X hQ hQX
  rw [signed_natAbs_sum X (fun n => ((momentDivisors Q n).card:ℝ)^B), momentDivisors_zero]
  have hpow : (1:ℝ)≤(Q:ℝ)^η :=
    Real.one_le_rpow (by exact_mod_cast hQ) hη.le
  have hzero : (Q:ℝ)^B≤ (X:ℝ)*(Q:ℝ)^η := calc
    _ ≤ (X:ℝ) := by exact_mod_cast hQX
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hpow
  calc
    _ ≤ (X:ℝ)*(Q:ℝ)^η + 2*(C*X*(Q:ℝ)^η) :=
      add_le_add hzero (mul_le_mul_of_nonneg_left (h Q X hQ) (by norm_num))
    _ = _ := by ring

end
end Patience.Sharp
