module
public import Patience.UpperFairFinite
import Mathlib.Tactic.FinCases

/-! # Integrality of the actual middle-cut witnesses and both filler blocks -/
open Matrix Patience.Tour
open scoped Matrix BigOperators
namespace Patience.Fair
@[expose] public noncomputable def integerRing : Subring ℝ := (Int.castRingHom ℝ).range

public theorem integer_mem (z : ℤ) : (z:ℝ)∈integerRing := ⟨z,rfl⟩

public theorem integer_abs {z : ℝ} (h : z∈integerRing) : |z|∈integerRing := by
  rcases abs_choice z with hh|hh
  · rw [hh]; exact h
  · rw [hh]; exact integerRing.neg_mem h

public theorem physical_integral {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hg : Hᵀ*H=((k+1:ℕ):ℝ) • 1) (hc : ∀ i,H i 0=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (a : Fin (length k)→ℝ) (ha : ∀ i,a i∈integerRing) (T : Finset (Fin (length k))) (p : Point k) :
    physicalVec H hg a (halfFill T) p ∈ integerRing := by
  rw [physicalVec,Pi.add_apply,constants_copy H hg hc]
  apply integerRing.add_mem
  · change (∑ t,(gridFrame H hg).U p t*a t)∈integerRing
    apply integerRing.sum_mem; intro t _
    apply integerRing.mul_mem _ (ha _)
    rw [grid_U]; split
    · rcases hs p.1 (col k t) with h|h <;> rw [h] <;> simp
    · exact integerRing.zero_mem
  · unfold halfFill; split <;> simp

public theorem middle_integral {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hg : Hᵀ*H=((k+1:ℕ):ℝ) • 1) (hc : ∀ i,H i 0=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (hk : 2≤k) {q : ℕ} (hq : 0<q) (l j : Fin (length k)) (hadj : l.val+1=j.val) :
    let S := middleCore H hg hc hs hk hq l j hadj
    (∀ i,S.x i∈integerRing) ∧ (∀ i,S.y i∈integerRing) := by
  let b := (q:ℝ)*((k+1:ℕ):ℝ)
  have hb : b∈integerRing := integerRing.mul_mem (natCast_mem integerRing _) (natCast_mem integerRing _)
  have hcoeff (u v : Fin (length k)) : Tour.resolvent _ b u v∈integerRing := by
    rw [resolvent_apply]; split
    · exact integerRing.pow_mem hb _
    · exact integerRing.zero_mem
  exact ⟨physical_integral H hg hc hs _ (hcoeff l) _,
     physical_integral H hg hc hs _ (fun t => hcoeff t j) _⟩

public theorem integer_filler {q : ℕ} (hq : 0<q) (p : ℕ) :
    ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι), Fintype.card ι=p+2 ∧
      ∃ T : @SplitCore ι f d q,(∀ i,T.x i∈integerRing) ∧ (∀ i,T.y i∈integerRing) := by
  have hx (i : Fin 2) : (pairCore hq).x i∈integerRing := by fin_cases i <;> simp [pairCore]
  have hy (i : Fin 2) : (pairCore hq).y i∈integerRing := by fin_cases i <;> simp [pairCore]
  induction p using Nat.twoStepInduction with
  | zero => exact ⟨Fin 2,inferInstance,inferInstance,by simp,pairCore hq,hx,hy⟩
  | one =>
    refine ⟨Fin 3,inferInstance,inferInstance,by simp,tripleCore hq,?_,?_⟩ <;> intro i <;>
      fin_cases i <;> simp [tripleCore]
  | more p ih _ =>
    obtain ⟨ι,f,d,h,T,hx',hy'⟩ := ih
    refine ⟨ι⊕Fin 2,inferInstance,inferInstance,by simp [h],sumCore T (pairCore hq),?_,?_⟩
    · rintro (i|i); exact hx' _; exact hx _
    · rintro (i|i); exact hy' _; exact hy _

public theorem integral_unit_costs {α : Type*} [Fintype α] [Nonempty α] (a : α→ℝ)
    (ha : ∀ i,0<a i) (hi : ∀ i,a i∈integerRing) (hu : ∃ i,a i=1) :
    rankCost (normalizeMass a) 1=∑ i,a i ∧
    roundedness (normalizeMass a)=ENNReal.ofReal (∑ i,a i) := by
  classical
  obtain ⟨j,hj⟩ := hu
  let s := ∑ i,a i
  have hs : 0<s := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hsi : s∈integerRing := integerRing.sum_mem fun i _ => hi i
  obtain ⟨D,hD⟩ := hsi
  have hDe : (D:ℝ)=s := hD
  have hDp : 0<D := by exact_mod_cast (hDe ▸ hs : (0:ℝ)<D)
  have hd : D∈clearing (normalizeMass a) := by
    intro i; obtain ⟨z,hz⟩ := hi i; refine ⟨z,?_⟩
    change (D:ℝ)*(s⁻¹*a i)=_
    rw [hDe,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]; exact hz.symm
  have h1 (i : α) : 1≤a i := by
    obtain ⟨z,hz⟩ := hi i
    have hz' : (z:ℝ)=a i := hz
    have hzp : 0<z := by exact_mod_cast (hz' ▸ ha i : (0:ℝ)<z)
    exact hz' ▸ (by exact_mod_cast hzp : (1:ℝ)≤z)
  let u : Fin 1 ↪ α := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  have hm : rankCost (normalizeMass a) 1 = s := by
    have h := rankCost_eq_of_repeated_min (p:=normalizeMass a) (v:=s⁻¹) (inv_pos.mpr hs)
      (fun i => by change _≤s⁻¹*a i; exact le_mul_of_one_le_right (inv_nonneg.mpr hs.le) (h1 i))
      (by decide : 0<1) u (fun _ => by change s⁻¹*a j=_; rw [hj,mul_one])
    simpa only [inv_inv] using h
  refine ⟨hm,le_antisymm ?_ ?_⟩
  · change _≤ENNReal.ofReal s; rw [←hDe]; exact roundedness_le _ D hDp hd
  · change ENNReal.ofReal s≤_; rw [←hm]; exact rankCost_le_roundedness _

end Patience.Fair
