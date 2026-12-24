module
public import Patience.UpperFairExact
public import Patience.UpperBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extreme maximizers for absorption and positive relations -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Midpoint extremality in a specified feasible set. -/
@[expose] public def MidExtreme {α : Type*} (S : Set (α → ℝ)) (x : α → ℝ) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, (∀ i,x i=(u i+w i)/2) → u=w

/-- In any nonempty compact set an attained linear maximum can be taken
at a midpoint-extreme point, without assuming strict convexity of the
feasible region or uniqueness of the original linear maximizer. -/
public theorem exists_extreme_max (S : Set (ι → ℝ)) (hs : IsCompact S) (hn : S.Nonempty) (a : ι → ℝ) :
    ∃ x ∈ S,(∀ z ∈ S,z ⬝ᵥ a ≤ x ⬝ᵥ a) ∧ MidExtreme S x := by
  let f (x : ι → ℝ) := x ⬝ᵥ a
  have hf : Continuous f := by change Continuous (fun x : ι→ℝ => ∑ i,x i*a i); fun_prop
  obtain ⟨z,hz,hzm⟩ := hs.exists_isMaxOn hn hf.continuousOn
  let T := S ∩ {x | f x=f z}
  have ht : IsCompact T := hs.inter_right (isClosed_eq hf continuous_const)
  let g (x : ι → ℝ) := ∑ i,x i^2
  obtain ⟨x,hx,hm⟩ := ht.exists_isMaxOn (show T.Nonempty from ⟨z,hz,rfl⟩)
    (f := g) (by unfold g; fun_prop)
  refine ⟨x,hx.1,fun w hw => (hzm hw).trans_eq hx.2.symm,?_⟩
  intro u hu w hw hmid
  have hmidf : f x=(f u+f w)/2 := by
    have hh (i) : x i*a i = (u i*a i+w i*a i)/2 := by rw [hmid]; ring
    simp only [f,dotProduct,hh,← Finset.sum_div,Finset.sum_add_distrib]
  have hfx : f x = f z := hx.2
  have hm1 : f u ≤ f z := hzm hu
  have hm2 : f w ≤ f z := hzm hw
  have hfu : f u = f z := by linarith only [hmidf,hfx,hm1,hm2]
  have hfw : f w = f z := by linarith only [hmidf,hfx,hm1,hm2]
  have hid : ∑ i,(u i - w i)^2=2*g u+2*g w-4*g x := by
    simp only [g,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [hmid]; ring
  have huG : g u ≤ g x := hm (show u ∈ T from ⟨hu,hfu⟩)
  have hwG : g w ≤ g x := hm (show w ∈ T from ⟨hw,hfw⟩)
  have hzsum : ∑ i,(u i-w i)^2=0 := le_antisymm
    (by linarith only [hid,huG,hwG])
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    sq_nonneg (u j-w j))).mp hzsum i (Finset.mem_univ i)
  nlinarith only [hh,sq_nonneg (u i - w i)]

@[expose] public def rowFace (A : Matrix ι κ ℝ) : Set (ι → ℝ) :=
  {x | IsMixed x ∧ RowGuarantee A x 0}

omit [Fintype κ] in
public theorem isCompact_rowFace (A : Matrix ι κ ℝ) : IsCompact (rowFace A) := by
  have he : rowFace A = {x | IsMixed x} ∩ ⋂ j,{x | 0 ≤ (x ᵥ* A) j} := by
    ext x; simp [rowFace,RowGuarantee]
  rw [he]
  apply isCompact_isMixed.inter_right (isClosed_iInter _)
  intro j; apply isClosed_le continuous_const
  change Continuous (fun x : ι → ℝ => ∑ i,x i*A i j); fun_prop

omit [Fintype ι] in
/-- A normalized nonnegative vector from the kernel, followed by an
extreme point of the same compact relation polytope, is the input to
selecting a circuit with nonnegative coefficients. -/
public theorem exists_extreme_relation (A : Matrix ι κ ℝ) (z : κ → ℝ)
    (hz : IsMixed z) (hAz : A *ᵥ z=0) :
    ∃ b, IsMixed b ∧ A *ᵥ b=0 ∧ MidExtreme {t | IsMixed t ∧ A *ᵥ t=0} b := by
  let S := {t : κ → ℝ | IsMixed t ∧ A *ᵥ t=0}
  have hs : IsCompact S := by
    apply isCompact_isMixed.inter_right (s := {t : κ → ℝ | IsMixed t})
      (t := {t : κ → ℝ | A *ᵥ t=0})
    exact isClosed_eq (by change Continuous (fun t : κ → ℝ => fun i => ∑ j,A i j*t j); fun_prop) continuous_const
  obtain ⟨b,hb,_,he⟩ := exists_extreme_max S hs ⟨z,hz,hAz⟩ 0
  exact ⟨b,hb.1,hb.2,he⟩

omit [Fintype ι] in
/-- The only kernel vectors on the positive support of an extreme normalized
nonnegative relation are scalar multiples of that relation. -/
public theorem extreme_relation_line (A : Matrix ι κ ℝ) (b : κ → ℝ) (hb : IsMixed b)
    (hAb : A *ᵥ b=0) (he : MidExtreme {t | IsMixed t ∧ A *ᵥ t=0} b)
    (z : κ → ℝ) (hAz : A *ᵥ z=0) (hs : ∀ j,b j=0 → z j=0) :
    z=(∑ i,z i) • b := by
  let t := ∑ i,z i
  let u := z - t • b
  have hsu : ∑ j,u j=0 := by
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hb.2,mul_one,t,sub_self]
  obtain ⟨e,hep,heps⟩ := Upper.exists_step_slacks b u hb.1
    (fun j hj => by simp [u,hj,hs j hj])
  have hPu : IsMixed (b+e • u) := by
    constructor
    · intro j; change 0 ≤ b j+e*u j
      have hh := (abs_le.mp (show |e*u j| ≤ b j by rw [abs_mul,abs_of_pos hep]; exact heps j)).1
      linarith
    · change ∑ j,(b j+e*u j)=1; rw [Finset.sum_add_distrib,←Finset.mul_sum,hsu,hb.2]; ring
  have hMu : IsMixed (b-e • u) := by
    constructor
    · intro j; change 0 ≤ b j-e*u j
      have hh := (abs_le.mp (show |e*u j| ≤ b j by rw [abs_mul,abs_of_pos hep]; exact heps j)).2
      linarith
    · change ∑ j,(b j-e*u j)=1; rw [Finset.sum_sub_distrib,←Finset.mul_sum,hsu,hb.2]; ring
  have hum : A *ᵥ u=0 := by simp [u,mulVec_sub,mulVec_smul,hAz,hAb]
  have hh := he (b+e • u) ⟨hPu,by simp [mulVec_add,mulVec_smul,hAb,hum]⟩
    (b-e • u) ⟨hMu,by simp [mulVec_sub,mulVec_smul,hAb,hum]⟩
    (by intro i; change b i=(b i+e*u i+(b i-e*u i))/2; ring)
  apply sub_eq_zero.mp
  change u=0
  funext i; have hv := congrFun hh i; change b i+e*u i = b i-e*u i at hv
  exact (mul_eq_zero.mp (show e*u i=0 by linarith only [hv])).resolve_left hep.ne'

end Patience.Fair
