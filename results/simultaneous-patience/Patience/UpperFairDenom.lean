module
public import Patience.UpperDet
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The denominator product of an integral rank-one array
We take the generator of the subgroup of all clearing integers. Applied to
the rows of the adjugate, this proves the joint bound without separately
bounding two determinants. One vector may be normalized on a proper
subset, accounting for slack columns in the augmented payoff matrix.
-/
open Matrix Set
open scoped BigOperators Matrix
namespace Patience.Fair

/-- All common signed denominators, including zero. -/
@[expose] public def clearing {α : Type*} (x : α → ℝ) : AddSubgroup ℤ where
  carrier := {d | ∀ i, ∃ z : ℤ, (d:ℝ)*x i=z}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    rintro a b ha hb i; obtain ⟨s,hs⟩ := ha i; obtain ⟨t,ht⟩ := hb i
    exact ⟨s+t,by push_cast; rw [add_mul,hs,ht]⟩
  neg_mem' := by
    rintro a ha i; obtain ⟨s,hs⟩ := ha i
    exact ⟨-s,by push_cast; rw [neg_mul,hs]⟩

public theorem mem_clearing {α : Type*} (x : α → ℝ) (d : ℤ) :
    d ∈ clearing x ↔ ∀ i, ∃ t : ℤ, (d:ℝ)*x i=t := Iff.rfl

/-- A rational vector has a positive least common denominator, dividing
every signed common denominator. -/
public theorem exists_primitive_denominator {α : Type*} (x : α → ℝ)
    (h : ∃ t : ℤ, t ≠ 0 ∧ t ∈ clearing x) :
    ∃ d : ℤ, 0 < d ∧ ∀ t : ℤ, t ∈ clearing x ↔ d ∣ t := by
  obtain ⟨g,hg⟩ := ((clearing x).isAddCyclic_iff_exists_zmultiples_eq).mp inferInstance
  have he : ∀ t : ℤ, t ∈ clearing x ↔ (g.natAbs : ℤ) ∣ t := by
    intro t; rw [← Int.mem_zmultiples_iff,Int.zmultiples_natAbs,hg]
  have hn : g.natAbs ≠ 0 := by
    obtain ⟨t,ht,ht'⟩ := h; intro hz
    have hh := (he t).1 ht'; rw [hz,Nat.cast_zero,zero_dvd_iff] at hh; exact ht hh
  exact ⟨g.natAbs,by exact_mod_cast Nat.pos_of_ne_zero hn,he⟩

/-- For Aᵢⱼ=c yᵢxⱼ integer and the two stated normalizations, the
product of least common denominators divides the scalar c. -/
public theorem rankOne_denominator_product {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℤ) (x : β → ℝ) (y : α → ℝ) (T : Finset α)
    (hx : ∑ j, x j=1) (hy : ∑ i ∈ T, y i=1) (c : ℝ) (hcn : c ≠ 0)
    (hf : ∀ i j, (A i j : ℝ)=c*y i*x j) :
    ∃ dx dy t : ℤ, 0 < dx ∧ 0 < dy ∧
      (∀ a : ℤ, a ∈ clearing x ↔ dx ∣ a) ∧
      (∀ a : ℤ, a ∈ clearing y ↔ dy ∣ a) ∧ (t:ℝ)=c ∧ dx*dy ∣ t := by
  classical
  let R (i : α) := ∑ j, A i j
  have hR (i : α) : (R i : ℝ)=c*y i := by
    simp only [R,Int.cast_sum,hf,← Finset.mul_sum,hx,mul_one]
  let t := ∑ i ∈ T,R i
  have ht : (t:ℝ)=c := by simp only [t,Int.cast_sum,hR,← Finset.mul_sum,hy,mul_one]
  have hxR (i : α) : R i ∈ clearing x := fun j => ⟨A i j,by rw [hR,hf]⟩
  have hxT : t ∈ clearing x := (clearing x).sum_mem (fun i _ => hxR i)
  obtain ⟨dx,hdx,hxd⟩ := exists_primitive_denominator x ⟨t,by intro hz; exact hcn (by simp [← ht,hz]),hxT⟩
  choose b hb using fun i => (hxd _).1 (hxR i)
  let u := ∑ i ∈ T,b i
  have htu : t = dx*u := by simp [t,hb,u,Finset.mul_sum]
  have hdx0 : (dx:ℝ) ≠ 0 := by exact_mod_cast hdx.ne'
  have hyu : u ∈ clearing y := by
    intro i; refine ⟨b i, (mul_left_cancel₀ hdx0 ?_)⟩
    calc (dx:ℝ)*((u:ℝ)*y i) = (t:ℝ)*y i := by rw [htu,Int.cast_mul,mul_assoc]
         _ = (R i : ℝ) := by rw [ht,hR]
         _ = (dx:ℝ)*(b i:ℝ) := by exact_mod_cast hb i
  obtain ⟨dy,hdy,hyd⟩ := exists_primitive_denominator y ⟨u,by
    intro hz
    have ht0 : t=0 := by simp [htu,hz]
    exact hcn (by simp [← ht,ht0]),hyu⟩
  obtain ⟨w,hw⟩ := (hyd _).1 hyu
  exact ⟨dx,dy,t,hdx,hdy,hxd,hyd,ht,w,by rw [htu,hw,mul_assoc]⟩

/-- Hadamard bound for every individual entry of the integer adjugate.
Unlike the centered grid bound, the signed transition difference runs
from -q to q. -/
public theorem abs_adjugate_entry_le {n : ℕ} (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (q : ℝ) (hq : 0 ≤ q) (hB : ∀ i j, |(B i j : ℝ)| ≤ q) (i j : Fin (n+1)) :
    |((B.adjugate i j : ℤ) : ℝ)| ≤ (q*Real.sqrt n)^n := by
  let M := B.submatrix j.succAbove i.succAbove
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Int.cast_mul,abs_mul]
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  change |((M.det:ℤ):ℝ)| ≤ _
  rw [Int.cast_det]
  apply (Upper.abs_det_le_col_lengths _).trans
  rw [show (q*Real.sqrt n)^n = ∏ _ : Fin n, q*Real.sqrt n by simp]
  apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
  intro k _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin n,q^2 := Finset.sum_le_sum fun l _ => by
      change ((B (j.succAbove l) (i.succAbove k) : ℤ):ℝ)^2 ≤ q^2
      exact sq_le_sq' (abs_le.mp (hB _ _)).1 (abs_le.mp (hB _ _)).2
    _ = (q*Real.sqrt n)^2 := by simp [mul_pow,mul_comm]

end Patience.Fair
