module
public import Patience.ButsonMinorMomentFouvryFactor
public import Patience.ButsonMinorPointFactorSum

/-! Exact reindexing of the actual truncated friable wave by the
Fouvry–Tenenbaum first-crossing triples. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Keep the last prime of the first-crossing factor explicit. -/
def fouvryTripleOf (w : ℕ×ℕ) : ℕ×ℕ×ℕ :=
  (w.1/w.1.maxPrimeFac,w.1.maxPrimeFac,w.2)

/-- The finite triple domain uses the actual positive integer
cutoff and prime factor data. -/
def fouvryOrderedTriples (X : ℕ) (y T : ℝ) : Finset (ℕ×ℕ×ℕ) :=
  (minorOrderedPairs X y (⌊T⌋₊+1) T).image fouvryTripleOf

/-- Each enumerated triple has the exact ordered factorization
conditions, true product cap and genuine friability. -/
theorem fouvryOrderedTriples_spec {X : ℕ} {y T : ℝ} (hT : 1≤T)
    {w : ℕ×ℕ×ℕ} (hw : w∈fouvryOrderedTriples X y T) :
    fouvryOrderedTriple T w.1 w.2.1 w.2.2 ∧
      w.1*w.2.1*w.2.2∈friables X y ∧ (w.2.1:ℝ)≤y := by
  classical
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hS,hB,hcap,hh,hm,hpre,hsort⟩ := mem_filter.mp hv
  obtain ⟨hv1,hv2⟩ := mem_product.mp hS
  have hv1p : 1<v.1 := by exact_mod_cast hT.trans_lt hm
  let p := v.1.maxPrimeFac
  let b := v.1/p
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hv1p
  have hc : b*p=v.1 := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hb : 0<b := Nat.div_pos (Nat.le_of_dvd (by omega : 0<v.1) Nat.maxPrimeFac_dvd) hp.pos
  have hmax : b.maxPrimeFac≤p := by
    have he : v.1.maxPrimeFac=max b.maxPrimeFac p := by
      conv_lhs => rw [←hc,Nat.maxPrimeFac_mul hb.ne' hp.ne_zero,hp.maxPrimeFac_eq_self]
    exact (max_le_iff.mp he.symm.le).1
  change fouvryOrderedTriple T b p v.2 ∧ b*p*v.2∈friables X y ∧ (p:ℝ)≤y
  refine ⟨⟨hp,hb,hh,hpre,?_,hmax,hsort⟩,?_,?_⟩
  · simpa only [hc] using hm
  · rw [hc]
    exact (friables_mul_mem_iff hcap).mpr ⟨hv1,hv2⟩
  · exact (mem_friables_iff.mp hv1).2.2 p hp Nat.maxPrimeFac_dvd

/-- The source's truncated friable sum reindexes exactly, without
losing waves or changing multiplicities. -/
theorem fouvryOrderedTriples_sum (X : ℕ) (y T : ℝ) (hT : 1≤T)
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ w∈fouvryOrderedTriples X y T, f (w.1*w.2.1*w.2.2)) =
      ∑ n∈(friables X y).filter (fun n : ℕ => T<(n:ℝ)), f n := by
  classical
  have hB : T<(⌊T⌋₊+1:ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one T)
  have hb (n : ℕ) : (⌊T⌋₊+1:ℝ)≤n ↔ T<(n:ℝ) := by
    constructor
    · exact fun hn => hB.trans_le hn
    · intro hn
      have h' : ⌊T⌋₊ < n := (Nat.floor_lt (by linarith)).mpr hn
      exact_mod_cast Nat.succ_le_of_lt h'
  have heq : (friables X y).filter (fun n : ℕ => (⌊T⌋₊+1:ℝ)≤n) =
      (friables X y).filter (fun n : ℕ => T<(n:ℝ)) := by
    ext n
    simp only [mem_filter,hb]
  rw [fouvryOrderedTriples,sum_image]
  · have hf (w : ℕ×ℕ) :
        (fouvryTripleOf w).1*(fouvryTripleOf w).2.1*(fouvryTripleOf w).2.2=w.1*w.2 := by
      change (w.1/w.1.maxPrimeFac)*w.1.maxPrimeFac*w.2=w.1*w.2
      rw [Nat.div_mul_cancel Nat.maxPrimeFac_dvd]
    simp only [hf]
    rw [minorOrderedPairs_sum X y _ T hT hB,heq]
  · intro v _ w _ h
    have h2 : v.2=w.2 := congrArg (fun t : ℕ×ℕ×ℕ => t.2.2) h
    have h1 := congrArg (fun t : ℕ×ℕ×ℕ => t.1*t.2.1) h
    change v.1/v.1.maxPrimeFac*v.1.maxPrimeFac = w.1/w.1.maxPrimeFac*w.1.maxPrimeFac at h1
    rw [Nat.div_mul_cancel Nat.maxPrimeFac_dvd,Nat.div_mul_cancel Nat.maxPrimeFac_dvd] at h1
    exact Prod.ext h1 h2

end
end Patience.Sharp
