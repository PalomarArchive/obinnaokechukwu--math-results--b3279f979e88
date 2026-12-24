module
public import Patience.PrimitiveStages
import all Patience.PrimitiveGuards
import all Patience.PrimitiveHistory

/-! # All large primes charged at an observable second loss -/

namespace Patience.Primitive
open Matrix FiniteLaw Rates

private theorem wide_capture {h q p : ℕ} (hr : Room h) (S : Fin h → Fin (sparseCount h) → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Fin 65)
    (M : Matrix (Fin h) (Fin (sparseCount h+binaryCount h+j.val)) ℤ) (hg : stageGuard M p) :
    capture (q:=q) (by have := hr.large; omega : 0<h) S u hu hu' (.inr (.inr j)) M p ≤
      (p:ℝ)⁻¹+((h:ℝ)^20)⁻¹ := by
  let : Fact p.Prime := ⟨hg.1⟩
  have hh : 0<h := by have := hr.large; omega
  change (independent (fun _ : Fin h => uniformFin (h^20) (Nat.pow_pos hh))).prob
    (fun y => (fun i => (((y i).val:ℤ):ZMod p)) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ _
  simpa using LastRank.wide_span (h:=h) (Nat.pow_pos (n:=20) hh) (M.map (Int.castRingHom (ZMod p))) hg.2.1

/-- A common stepwise bound suffices above the modulus cutoff; it is evaluated on
fixed *past* matrices. Distinct sparse, binary and wide laws all occur. -/
public theorem large_fresh_cap {h q p : ℕ} (hr : Room h) (S : Fin h → Fin (sparseCount h) → Bool)
    (u : ℝ) (hu : 0<u) (hu' : u≤1/2) (hk : (2:ℝ)^44*Real.log h≤u*h)
    (j : Stages h) (M : Matrix (Fin h) (Fin (timeOf j)) ℤ) (hp : h^6<p) (hg : stageGuard M p) :
    capture (q:=q) (by have := hr.large; omega : 0<h) S u hu.le (by linarith) j M p ≤ 2*((h:ℝ)⁻¹)^6 := by
  have hH : 1≤(h:ℝ) := by exact_mod_cast (by have := hr.large; omega : 1≤h)
  have hinv : (h:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hH
  have h6 := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) h)) 6
  have dec (n : ℕ) (hn : 6≤n) : ((h:ℝ)⁻¹)^n ≤ ((h:ℝ)⁻¹)^6 :=
    pow_le_pow_of_le_one (by positivity) hinv hn
  rcases j with j|j|j
  · exact (sparse_capture hr S u hu hu' hk j M hg).trans ((dec 20 (by decide)).trans (by linarith))
  · obtain ⟨hd,hT⟩ := binary_dimensions hr j
    exact ((binary_capture hr S u hu.le (by linarith) j M hg).trans (large_binary hr hd hT hp)).trans
      ((dec 15 (by decide)).trans (by linarith))
  · refine (wide_capture hr S u hu.le (by linarith) j M hg).trans ?_
    have hn : ((p:ℝ)⁻¹) ≤ ((h:ℝ)^6)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast hp.le)
    have h20 := dec 20 (by decide)
    rw [inv_pow,inv_pow] at h20
    rw [inv_pow]
    linarith

/-- The large-prime bad event counts only trajectories with the first real
determinant nonzero and the good half-prefix support. Those conditions are used
only to cover the event, never to condition a fresh-column law. -/
public theorem large_failure {h q : ℕ} (hr : Room h) (hq : 0<q) (hlq : Real.log q≤h)
    (S : Fin h → Fin (sparseCount h) → Bool) (u : ℝ) (hu : 0<u) (hu' : u≤1/2)
    (hk : (2:ℝ)^44*Real.log h≤u*h) :
    (experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65) (by have := hr.large; omega : 0<h)
      u hu.le (by linarith)).prob (fun x =>
      let X := path q S x
      (headMatrix X h).det ≠ 0 ∧ ¬badSupport (headMatrix X (h/2)) (h/65536) ∧
      ∃ (p : ℕ) (_ : p.Prime), h^6<p ∧ ((headMatrix X (h+1)).map (Int.castRingHom (ZMod p))).rank<h) ≤
      (h+1:ℕ)*(h^3:ℕ)*(2*((h:ℝ)⁻¹)^6) := by
  classical
  have horder := (stage_sizes hr).2.2.2.2
  let μ := experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65) (by have := hr.large; omega : 0<h)
    u hu.le (by linarith)
  let G := fun (j : Stages h) (M : Matrix (Fin h) (Fin (timeOf j)) ℤ) (p : ℕ) => h^6<p ∧ stageGuard M p
  let E := fun (j : Stages h) (x : Draw h (sparseCount h) (binaryCount h) 65) =>
    let M := headMatrix (path q S x) (timeOf j)
    ∃ p ∈ prefixPrimes Mᵀ, G j M p ∧
      (fun i => (sampledMatrix q S x i j : ZMod p)) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range
  have H (j : Stages h) : μ.prob (E j) ≤ (h^3:ℕ)*(2*((h:ℝ)⁻¹)^6) :=
    large_charge_at hr.large hq hlq S u hu.le (by linarith) j (by have := timeOf_lt j; omega)
      (G j) _ (by positivity) (fun M p H => large_fresh_cap hr S u hu hu' hk j M H.1 H.2)
  refine (union_bound μ (Finset.univ : Finset (Stages h)) E _ ?_).trans ?_
  · intro x H
    obtain ⟨hdet,hsup,p,hpri,hgt,hfail⟩ := H
    let : Fact p.Prime := ⟨hpri⟩
    let X := path q S x
    obtain ⟨r,hin,_,hless,hlose⟩ := bad_prime_has_charged_loss X hdet hfail
    obtain ⟨j,hj⟩ := exists_phase_at (s:=sparseCount h) (t:=binaryCount h) (f:=65)
      (by rw [horder]; exact r.isLt)
    have hnorm : ∀ (H : h/2≤timeOf j), normalOK (headMatrix X (timeOf j)) p (gap h) := by
      intro hle
      exact support_propagates X hle hpri hsup
    refine ⟨j,Finset.mem_univ _,p,?_,⟨hgt,hpri,?_,hnorm⟩,?_⟩
    · rwa [hj]
    · rwa [hj]
    · have he : X r.val = (sampledMatrix q S x).col j := by
        rw [← hj]; exact chronological_at _ _
      change (fun i => (X r.val i : ZMod p)) ∈ ((headMatrix X r.val).map (Int.castRingHom (ZMod p))).mulVecLin.range at hlose
      rwa [hj,← show (fun i => (X r.val i : ZMod p)) = (fun i => (sampledMatrix q S x i j : ZMod p)) by rw [he]; rfl]
  · refine (Finset.sum_le_sum (fun j _ => H j)).trans_eq ?_
    have hc : Fintype.card (Stages h) = h+1 := by simp [Stages,Phase,Nat.add_assoc] at horder ⊢; omega
    simp [hc,mul_assoc]

end Patience.Primitive
