module
public import Patience.UpperFairSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive kernel certificate imposes cost on every exact optimum -/
open Matrix Set
open scoped Matrix BigOperators ENNReal
namespace Patience.Fair

/-- All data asserted by a finite two-sided signed null certificate. No
optimality, patience, or reachability conclusions occur as fields. -/
public structure SignedWitness (α : Type*) [Fintype α] (q : ℕ) where
  M : Matrix α α ℤ
  bounded : ∀ i j, |M i j| ≤ q
  left : α → ℝ
  right : α → ℝ
  lpos : ∀ i, 0 < left i
  rpos : ∀ i, 0 < right i
  lunit : ∃ i, left i=1
  runit : ∃ i, right i=1
  lnull : left ᵥ* M.map (fun z : ℤ => (z:ℝ))=0
  rnull : M.map (fun z : ℤ => (z:ℝ)) *ᵥ right=0
  lker : ∀ z,z ᵥ* M.map (fun a : ℤ => (a:ℝ))=0 → ∃ t : ℝ,z=t • left
  rker : ∀ z,M.map (fun a : ℤ => (a:ℝ)) *ᵥ z=0 → ∃ t : ℝ,z=t • right
  active : ∀ j,∃ i,M i j≠0

private theorem mixed_in_line {α : Type*} [Fintype α] [Nonempty α] (a p : α→ℝ)
    (ha : ∀ i,0<a i) (hp : IsMixed p) (he : ∃ t : ℝ,p=t • a) : p=normalizeMass a := by
  obtain ⟨t,rfl⟩ := he
  have hsum : t*(∑ i,a i)=1 := by simpa only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum] using hp.2
  have hpos := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have ht := (eq_div_iff hpos.ne').mpr hsum
  simp only [one_div] at ht; rw [ht]; rfl

private theorem unit_mass_patience {α : Type*} [Fintype α] [Nonempty α] (a : α→ℝ)
    (ha : ∀ i,0<a i) (hu : ∃ i,a i=1) : (∑ i,a i) ≤ rankCost (normalizeMass a) 1 := by
  let x := normalizeMass a
  obtain ⟨j,hj⟩ := hu
  have hx : 0<x j := normalizeMass_pos a ha j
  have hmem := (mem_positiveCoords x).2 ⟨j,hx,rfl⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hmem
  have hlo := rankProb_succ_mono x (Nat.zero_le k) hk
  rw [rankProb_succ_of_lt x hk,he] at hlo
  change (∑ i,a i) ≤ (rankProb x 1)⁻¹
  change rankProb x 1 ≤ (∑ i,a i)⁻¹ * a j at hlo
  rw [hj,mul_one] at hlo
  simpa only [inv_inv] using inv_anti₀ (rankProb_succ_pos x (Nat.zero_lt_of_lt hk)) hlo

public theorem rankCost_le_roundedness {α : Type*} [Fintype α] (p : α→ℝ) :
    ENNReal.ofReal (rankCost p 1) ≤ roundedness p :=
  le_iInf fun d => ENNReal.ofReal_le_ofReal (rankCost_le_clearing p d.val d.property.1 d.property.2 1)

public theorem witness_unique {α : Type*} [Fintype α] [Nonempty α] {q : ℕ} (hq : 0<q)
    (S : SignedWitness α q) :
    let G := signedGame S.M q hq S.bounded
    (∀ x (hx : IsMixed x),RowHalf G x hx ↔ x=normalizeMass S.left) ∧
    (∀ y (hy : IsMixed y),ColHalf G y hy ↔ y=normalizeMass S.right) := by
  let A := S.M.map (fun z:ℤ => (z:ℝ))
  constructor
  · intro x hx
    rw [rowHalf_iff,signed_row_local]
    constructor
    · intro h
      apply mixed_in_line S.left x S.lpos hx <| S.lker _ ?_
      have hs : ∑ j,(x ᵥ* A) j*S.right j=0 := by
        change (x ᵥ* A) ⬝ᵥ S.right=0; rw [←dotProduct_mulVec,S.rnull,dotProduct_zero]
      funext j; exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun l (_ : l ∈ Finset.univ) => mul_nonneg (h.1 l) (S.rpos l).le)).mp hs j (Finset.mem_univ j))).resolve_right (S.rpos j).ne'
    · rintro rfl
      exact ⟨fun j => by rw [normalizeMass,smul_vecMul,S.lnull,smul_zero]; rfl,
        signed_absorbs _ _ hq _ _ (normalizeMass_pos S.left S.lpos) S.active⟩
  · intro y hy
    rw [colHalf_iff,signed_col_local]
    constructor
    · intro h
      apply mixed_in_line S.right y S.rpos hy <| S.rker _ ?_
      have hs : ∑ i,S.left i * (-(A *ᵥ y) i)=0 := by
        simp only [mul_neg,Finset.sum_neg_distrib,neg_eq_zero]
        change S.left ⬝ᵥ (A *ᵥ y)=0; rw [dotProduct_mulVec,S.lnull,zero_dotProduct]
      funext i
      have hh := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun l (_ : l ∈ Finset.univ) => mul_nonneg (S.lpos l).le (neg_nonneg.mpr (h l)))).mp hs i (Finset.mem_univ i))).resolve_left (S.lpos i).ne'
      exact neg_eq_zero.mp hh
    · rintro rfl; intro i; rw [normalizeMass,mulVec_smul,S.rnull,smul_zero]; rfl

/-- The same actual fair game forces both masses, in both source objectives. -/
public theorem witness_lower {q n : ℕ} [NeZero n] (hq : 0<q) (S : SignedWitness (Fin n) q) :
    let t := ENNReal.ofReal (min (∑ i,S.left i) (∑ j,S.right j))
    t ≤ F q n ∧ t ≤ R q n := by
  let G := signedGame S.M q hq S.bounded
  obtain ⟨hr,hc⟩ := witness_unique hq S
  have hx := normalizeMass_isMixed S.left S.lpos
  have hy := normalizeMass_isMixed S.right S.rpos
  have ha : Admissible q G := ⟨signed_grid _ _ hq _,_,_,hx,hy,(hr _ hx).2 rfl,(hc _ hy).2 rfl⟩
  have he (f : (Fin n → ℝ) → ℝ≥0∞) (hf : ∀ p,ENNReal.ofReal (rankCost p 1)≤f p) :
      ENNReal.ofReal (min (∑ i,S.left i) (∑ j,S.right j)) ≤ fairWorst q n f := by
    apply le_trans _ (le_iSup (f := fun g : {g : Game (Fin n) (Fin n) // Admissible q g} =>
      min (⨅ (u : {u : Fin n → ℝ // ∃ hu : IsMixed u,RowHalf g.val u hu}),f u.val)
          (⨅ (u : {u : Fin n → ℝ // ∃ hu : IsMixed u,ColHalf g.val u hu}),f u.val)) ⟨G,ha⟩)
    apply le_min <;> apply le_iInf
    · rintro ⟨x,hx,h⟩; change _ ≤ f x; rw [(hr x hx).1 h]
      exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (unit_mass_patience S.left S.lpos S.lunit))).trans (hf _)
    · rintro ⟨y,hy,h⟩; change _ ≤ f y; rw [(hc y hy).1 h]
      exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (unit_mass_patience S.right S.rpos S.runit))).trans (hf _)
  exact ⟨he _ (fun _ => le_rfl),he _ rankCost_le_roundedness⟩

end Patience.Fair
