module
public import OrdinalGraphEmbeddings.IntegralCovering
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Order.Field

/-! # Real fractional covering

The minimizing weight exists by compactness after literal coordinatewise
capping at one. The integer comparison uses actual rounding upward. -/
@[expose] public section
open scoped BigOperators
open Filter Topology
namespace OrdinalGraphEmbeddings
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def FractionalCover (H : Finset (Finset V)) (w : V→ℝ) : Prop :=
  (∀ i,0≤w i) ∧ ∀ S∈H,1≤∑ i∈S,w i

noncomputable def tauStar (H : Finset (Finset V)) : ℝ :=
  sInf {t | ∃ w : V→ℝ, FractionalCover H w ∧ ∑ i,w i=t}

omit [Fintype V] [DecidableEq V] in
theorem fractional_one_cover (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    FractionalCover H (fun _=>1) := by
  refine ⟨fun _=>by norm_num,?_⟩
  intro S hS
  obtain ⟨i,hi⟩ := hH S hS
  exact Finset.single_le_sum (f:=fun _ : V=>(1:ℝ)) (fun _ _ => by norm_num) hi

omit [Fintype V] [DecidableEq V] in
theorem fractional_cap (H : Finset (Finset V)) {w : V→ℝ} (hw : FractionalCover H w) :
    FractionalCover H (fun i=>min (w i) 1) := by
  classical
  refine ⟨fun i=>le_min (hw.1 i) (by norm_num),?_⟩
  intro S hS
  by_cases h : ∃ i∈S,1≤w i
  · obtain ⟨i,hi,hei⟩ := h
    have hsum : min (w i) 1≤∑ j∈S,min (w j) 1 :=
      Finset.single_le_sum (fun j _=>le_min (hw.1 j) (by norm_num)) hi
    rw [min_eq_right hei] at hsum
    exact hsum
  · have he : ∑ i∈S,min (w i) 1=∑ i∈S,w i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact min_eq_left (le_of_lt (lt_of_not_ge (fun h' => h ⟨i,hi,h'⟩)))
    rw [he]
    exact hw.2 S hS

omit [DecidableEq V] in
theorem fractional_values_bddBelow (H : Finset (Finset V)) :
    BddBelow {t : ℝ | ∃ w : V→ℝ,FractionalCover H w ∧ ∑ i,w i=t} := by
  refine ⟨0,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact Finset.sum_nonneg (fun i _=>hw.1 i)

omit [DecidableEq V] in
theorem tauStar_le {H : Finset (Finset V)} {w : V→ℝ} (hw : FractionalCover H w) :
    tauStar H≤∑ i,w i := csInf_le (fractional_values_bddBelow H) ⟨w,hw,rfl⟩

omit [DecidableEq V] in
theorem tauStar_attained (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    ∃ w : V→ℝ,FractionalCover H w ∧ (∀ i,w i≤1) ∧ ∑ i,w i=tauStar H := by
  classical
  let C : Set (V→ℝ) := Set.Icc (fun _=>0) (fun _=>1) ∩
      ⋂ S : {S // S∈H}, {w | (1:ℝ)≤∑ i∈S.val,w i}
  have hC : IsCompact C := by
    apply (isCompact_Icc).inter_right
    apply isClosed_iInter
    intro S
    exact isClosed_le continuous_const (continuous_finsetSum _ (fun i _=>continuous_apply i))
  have hNE : C.Nonempty := by
    refine ⟨fun _=>1,⟨⟨fun _=>by norm_num,fun _=>le_rfl⟩,?_⟩⟩
    exact Set.mem_iInter.mpr (fun S=>(fractional_one_cover H hH).2 S.val S.property)
  obtain ⟨w,hw,hmin⟩ := hC.exists_isMinOn hNE
    (continuous_finsetSum Finset.univ (fun i _=>continuous_apply i)).continuousOn
  have hf : FractionalCover H w := ⟨hw.1.1,fun S hS=>Set.mem_iInter.mp hw.2 ⟨S,hS⟩⟩
  refine ⟨w,hf,hw.1.2,le_antisymm ?_ (tauStar_le hf)⟩
  apply le_csInf
  · exact ⟨_,w,hf,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    let y (i : V) := min (z i) 1
    have hy := fractional_cap H hz
    have hym : y∈C := by
      refine ⟨⟨hy.1,fun i=>min_le_right _ _⟩,Set.mem_iInter.mpr (fun S=>hy.2 S.val S.property)⟩
    exact (hmin hym).trans (Finset.sum_le_sum (fun i _=>min_le_left _ _))

omit [DecidableEq V] in
theorem tauStar_nonneg (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) : 0≤tauStar H := by
  obtain ⟨w,hw,_,h⟩ := tauStar_attained H hH
  rw [←h]
  exact Finset.sum_nonneg (fun i _=>hw.1 i)

omit [DecidableEq V] in
theorem tauStar_lower_ratio (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    {b : ℕ} (hb : 0<b) : tauStar H≤(tau_b H b:ℝ)/(b:ℝ) := by
  obtain ⟨m,hm,hmt⟩ := tau_b_attained H b hH
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  let w (i : V) := (m i:ℝ)/(b:ℝ)
  have hw : FractionalCover H w := by
    refine ⟨fun i=>div_nonneg (Nat.cast_nonneg _) hb'.le,?_⟩
    intro S hS
    unfold w
    rw [←Finset.sum_div]
    apply (le_div_iff₀ hb').mpr
    rw [one_mul,←Nat.cast_sum]
    exact_mod_cast (hm S hS)
  have h := tauStar_le hw
  unfold w at h
  rw [←Finset.sum_div,←Nat.cast_sum,hmt] at h
  exact h

omit [DecidableEq V] in
theorem tauStar_upper_ratio (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    {b : ℕ} (hb : 0<b) : (tau_b H b:ℝ)/(b:ℝ)≤tauStar H+Fintype.card V/(b:ℝ) := by
  obtain ⟨w,hw,_,hwt⟩ := tauStar_attained H hH
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  let m (i : V) : ℕ := ⌈(b:ℝ)*w i⌉₊
  have hm : IntegralCover H b m := by
    intro S hS
    have h : (b:ℝ)≤∑ i∈S,(m i:ℝ) := calc
      (b:ℝ) = (b:ℝ)*1 := by ring
      _ ≤ (b:ℝ)*∑ i∈S,w i := mul_le_mul_of_nonneg_left (hw.2 S hS) hb'.le
      _ = ∑ i∈S,(b:ℝ)*w i := Finset.mul_sum S _ _
      _ ≤ ∑ i∈S,(m i:ℝ) := Finset.sum_le_sum (fun i _=>Nat.le_ceil _)
    rw [←Nat.cast_sum] at h
    exact_mod_cast h
  have hceil : ∑ i,(m i:ℝ)≤(b:ℝ)*tauStar H+Fintype.card V := calc
    _ ≤ ∑ i,((b:ℝ)*w i+1) := Finset.sum_le_sum (fun i _=>
      (Nat.ceil_lt_add_one (mul_nonneg hb'.le (hw.1 i))).le)
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,hwt];simp
  have ht : (tau_b H b:ℝ)≤∑ i,(m i:ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast (tau_b_le hm)
  apply (div_le_iff₀ hb').mpr
  have hmul := ht.trans hceil
  rw [add_mul,div_mul_cancel₀ _ hb'.ne',mul_comm (tauStar H)]
  exact hmul

omit [DecidableEq V] in
theorem tau_b_ratio_bounds (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    {b : ℕ} (hb : 0<b) :
    tauStar H≤(tau_b H b:ℝ)/(b:ℝ) ∧
      (tau_b H b:ℝ)/(b:ℝ)≤tauStar H+Fintype.card V/(b:ℝ) :=
  ⟨tauStar_lower_ratio H hH hb,tauStar_upper_ratio H hH hb⟩

omit [DecidableEq V] in
theorem tau_b_div_tendsto (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    Tendsto (fun b : ℕ=>(tau_b H b:ℝ)/(b:ℝ)) atTop (𝓝 (tauStar H)) := by
  have hn : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    obtain ⟨N,hN⟩ := exists_nat_gt y
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.le.trans (by exact_mod_cast hn)
  have hlim : Tendsto (fun n : ℕ=>tauStar H+Fintype.card V/(n:ℝ)) atTop (𝓝 (tauStar H)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=tauStar H)).add
      (hn.const_div_atTop (Fintype.card V:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
    exact tauStar_lower_ratio H hH hb
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
    exact tauStar_upper_ratio H hH hb

theorem anchor_ratio_bounds {n : ℕ} (H : Finset (Finset (Fin n))) (hH : ∀ S∈H,S.Nonempty)
    {b : ℕ} (hb : 0<b) :
    1+tauStar H≤((b+tau_b H b:ℕ):ℝ)/(b:ℝ) ∧
      ((b+tau_b H b:ℕ):ℝ)/(b:ℝ)≤1+tauStar H+n/(b:ℝ) := by
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  obtain ⟨hl,hu⟩ := tau_b_ratio_bounds H hH hb
  rw [Fintype.card_fin] at hu
  push_cast
  rw [add_div,div_self hb']
  constructor
  · linarith
  · linarith

theorem anchor_ratio_tendsto {n : ℕ} (H : Finset (Finset (Fin n))) (hH : ∀ S∈H,S.Nonempty) :
    Tendsto (fun b : ℕ=>((b+tau_b H b:ℕ):ℝ)/(b:ℝ)) atTop (𝓝 (1+tauStar H)) := by
  apply Tendsto.congr' _ ((tendsto_const_nhds (x:=(1:ℝ))).add (tau_b_div_tendsto H hH))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
  have h : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  push_cast
  rw [add_div,div_self h]

/-- Positivity proof field for the ratio-bound graph, retaining
the original implicit multiplicity index. -/
theorem anchor_graph_ratio_bounds_positive_coordinates {n : ℕ} (_hn : 0<n)
    {_b : ℕ} : 1≤n+1 := by
  omega

/-- Literal finite graph dimensions from the anchored arbitrary family,
not a surrogate integer objective. -/
theorem anchor_graph_ratio_bounds {n : ℕ} (H : Finset (Finset (Fin n)))
    (hn : 0<n) (hNE : H.Nonempty) (hH : ∀ S∈H,S.Nonempty) {b : ℕ} (hb : 0<b) :
    let G := separatedCutGraph (X:=ℕ)
      (@anchor_graph_ratio_bounds_positive_coordinates n hn b) (anchorCutFamily H hn hH)
    1+tauStar H≤((D_b G b).toNat:ℝ)/(b:ℝ) ∧
      ((D_b G b).toNat:ℝ)/(b:ℝ)≤1+tauStar H+n/(b:ℝ) := by
  dsimp only
  rw [anchor_graph_D_b H hn hNE hH b,ENat.toNat_natCast]
  exact anchor_ratio_bounds H hH hb

/-- Positivity proof field for the ratio-limit graph. -/
theorem anchor_graph_ratio_tendsto_positive_coordinates {n : ℕ} (_hn : 0<n) :
    1≤n+1 := by
  omega

theorem anchor_graph_ratio_tendsto {n : ℕ} (H : Finset (Finset (Fin n)))
    (hn : 0<n) (hNE : H.Nonempty) (hH : ∀ S∈H,S.Nonempty) :
    let G := separatedCutGraph (X:=ℕ) (anchor_graph_ratio_tendsto_positive_coordinates hn) (anchorCutFamily H hn hH)
    Tendsto (fun b : ℕ=>((D_b G b).toNat:ℝ)/(b:ℝ)) atTop (𝓝 (1+tauStar H)) := by
  dsimp only
  apply Tendsto.congr' _ (anchor_ratio_tendsto H hH)
  filter_upwards [] with b
  rw [anchor_graph_D_b H hn hNE hH b,ENat.toNat_natCast]

end OrdinalGraphEmbeddings
