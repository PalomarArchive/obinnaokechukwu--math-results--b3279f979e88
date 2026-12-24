module
public import Patience.ButsonLocalPushforward
public import Patience.ButsonLocalFourier

/-! # Transport of additive frequencies under prime-power reduction

The phase factors match before and after summing the radix fibers. This is
the reindexing within a conductor block in the source's Lemma A.3. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

def localScaleFrequency (p m l : ℕ) (a : ZMod (p^m)) : ZMod (p^(m+l)) :=
  ((p^l*a.val : ℕ) : ZMod (p^(m+l)))

theorem localScaleFrequency_val {p : ℕ} (hp : p.Prime) (m l : ℕ) (a : ZMod (p^m)) :
    (localScaleFrequency p m l a).val = p^l*a.val := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply ZMod.val_natCast_of_lt
  rw [pow_add,Nat.mul_comm (p^m) (p^l)]
  exact (Nat.mul_lt_mul_left (pow_pos hp.pos l)).mpr a.val_lt

private theorem localNatChar {d : ℕ} [NeZero d] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod d) = Complex.exp (2*(Real.pi:ℂ)*Complex.I*n/d) := by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=d) (n:ℤ))

theorem localScaleFrequency_char {p : ℕ} (hp : p.Prime) (m l : ℕ)
    (a : ZMod (p^m)) (b : ZMod (p^(m+l))) [NeZero (p^m)] [NeZero (p^(m+l))] :
    ZMod.stdAddChar (localScaleFrequency p m l a * b) =
      ZMod.stdAddChar (a * localReduction p m l b) := by
  have hh : localScaleFrequency p m l a * b =
      ((p^l*a.val*b.val : ℕ) : ZMod (p^(m+l))) := by
    simp only [localScaleFrequency,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hl : a * localReduction p m l b = ((a.val*b.val : ℕ):ZMod (p^m)) := by
    have hb := congrArg (localReduction p m l) (ZMod.natCast_zmod_val b)
    rw [map_natCast] at hb
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,hb]
  rw [hh,hl,localNatChar,localNatChar]
  congr 1
  simp only [Nat.cast_mul,Nat.cast_pow]
  have hn : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  rw [pow_add (p:ℂ) m l]
  field_simp

theorem localSmoothWave_scale {p : ℕ} (hp : p.Prime) (m l : ℕ) (α y : ℝ)
    (a : ZMod (p^m)) [NeZero (p^m)] [NeZero (p^(m+l))] :
    localSmoothWave p (m+l) α y (localScaleFrequency p m l a) =
      localSmoothWave p m α y a := by
  unfold localSmoothWave
  simp_rw [localScaleFrequency_char hp]
  exact localSmoothWeight_pushforward_sum hp m l α y (fun r => ZMod.stdAddChar (a*r))

/-- A frequency's entire cubic term is unchanged after expressing it at
its lower modulus. The prime-power partition into these blocks is separate. -/
theorem localSmoothContribution_scale {p : ℕ} (hp : p.Prime) (m l N : ℕ) (α y : ℝ)
    (a : ZMod (p^m)) [NeZero (p^m)] [NeZero (p^(m+l))] :
    ZMod.stdAddChar (localScaleFrequency p m l a * (-(N : ZMod (p^(m+l))))) *
        (localSmoothWave p (m+l) α y (localScaleFrequency p m l a))^3 =
      ZMod.stdAddChar (a * (-(N : ZMod (p^m)))) * (localSmoothWave p m α y a)^3 := by
  rw [localSmoothWave_scale hp,localScaleFrequency_char hp]
  rw [map_neg,map_natCast]

end
end Patience.Sharp
