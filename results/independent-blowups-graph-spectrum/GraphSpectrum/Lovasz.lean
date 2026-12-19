module

public import Mathlib.Algebra.BigOperators.Field
public import GraphSpectrum.Lovasz.Handle
public import GraphSpectrum.Cycles
public import GraphSpectrum.Ratio

@[expose] public section

/-!
# Lovász bounds and strict failure (§6.1)

Normalize the weighted Fourier vectors of the cycle to ordinary Euclidean
unit vectors. The constant mode supplies a unit handle with equal squared
overlaps. This proves both inequalities involving θ in the cycle display.
-/

open Finset Filter
namespace GraphSpectrum
open Cycles

private theorem of_weighted {G : Graph} {I : Type} [Fintype I]
    (u : G.V → I → ℝ) (w : I → ℝ) (o : I) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ho : 0 < w o) (ha : 0 < a) (hu : ∀ x, u x o = 1)
    (hd : ∀ x, ∑ i, w i * u x i * u x i = a)
    (hz : ∀ x y, ¬ G.conf x y → ∑ i, w i * u x i * u y i = 0) :
    a / w o ∈ G.handleBounds := by
  classical
  let v (x : G.V) (i : I) := Real.sqrt (w i / a) * u x i
  let h (i : I) : ℝ := if i = o then 1 else 0
  have he (x y) : ∑ i, v x i * v y i = (∑ i, w i * u x i * u y i) / a := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold v
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg (hw i) ha.le)]
    ring
  refine ⟨div_pos ha ho, I, inferInstance, v, h, ?_, ?_, ?_, ?_⟩
  · simp [h]
  · exact fun x => by rw [he,hd,div_self ha.ne']
  · exact fun x y hxy => by rw [he,hz x y hxy,zero_div]
  · intro x
    have hh : ∑ i, h i * v x i = Real.sqrt (w o / a) := by simp [h,v,hu]
    rw [hh,Real.sq_sqrt (div_nonneg ho.le ha.le),one_div,inv_div]

theorem cycle_theta {r : ℕ} (ho : Odd r) (hr : 5 ≤ r) :
    (Graph.cycle r).capacity ≤ (Graph.cycle r).theta ∧
    (Graph.cycle r).theta ≤ r * Real.cos (Real.pi / r) / (1 + Real.cos (Real.pi / r)) ∧
    r * Real.cos (Real.pi / r) / (1 + Real.cos (Real.pi / r)) < (r : ℝ) / 2 := by
  let : NeZero r := ⟨by omega⟩
  let c := Real.cos (Real.pi / r)
  have hc : 0 < c := (angle_bounds hr).1
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨capacity_le_theta _, ?_, (odd_cycle ho hr).2.2⟩
  apply csInf_le (show BddBelow (Graph.cycle r).handleBounds from ⟨0,fun _ h => h.1.le⟩)
  obtain ⟨u,hu,hd,hz⟩ := fourier_vectors hr c
  have hzero : weight c ((0 : ZMod r), true) = 1 + c := by simp [weight, add_comm]
  change (r : ℝ) * c / (1 + c) ∈ (Graph.cycle r).handleBounds
  rw [← hzero]
  exact of_weighted u (weight c) (0,true) (r * c)
    (fun i => frequency_nonneg ho hr i.1) (by rw [hzero]; positivity) (mul_pos hr' hc) hu hd hz

theorem theta_failure {G : Graph} (hG : Nonempty G.V) (hlt : G.theta < G.kappa) :
    ∃ m : ℕ, 0 < m ∧ ∃ f ∈ spectrum, f (G.blowup m) < m * f G := by
  have hg : 1 < G.kappa / G.capacity :=
    (one_lt_div (Graph.capacity_pos hG)).2 ((capacity_le_theta G).trans_lt hlt)
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((maxRatio_limit hG hG).eventually_const_lt hg)).exists
  obtain ⟨f,hf,he⟩ := (maxRatio_attained hG hG hm).1
  have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  exact ⟨m,hm,f,hf,(one_lt_div ((show IsSpectral f from hf).pos hB)).mp (hm'.trans_eq he.symm)⟩

theorem odd_cycle_failure {r : ℕ} (ho : Odd r) (hr : 5 ≤ r) :
    ∃ m : ℕ, 0 < m ∧ ∃ f ∈ spectrum,
      f ((Graph.cycle r).blowup m) < m * f (Graph.cycle r) := by
  apply theta_failure (show Nonempty (Graph.cycle r).V from ⟨⟨0,by omega⟩⟩)
  rw [(odd_cycle ho hr).1]
  exact (cycle_theta ho hr).2.1.trans_lt (cycle_theta ho hr).2.2

theorem heptagon_ratio :
    (1 + Real.cos (Real.pi / 7)) / (2 * Real.cos (Real.pi / 7)) ≤
      (Graph.cycle 7).kappa / (Graph.cycle 7).capacity := by
  have hG : Nonempty (Graph.cycle 7).V := ⟨(0 : Fin 7)⟩
  have h := odd_cycle (r := 7) (by decide) (by decide)
  have hk := h.1
  have ht := h.2.1
  have hc := (angle_bounds (r := 7) (by decide)).1
  push_cast at hk ht hc
  rw [hk, div_le_div_iff₀ (by positivity) (Graph.capacity_pos hG)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + Real.cos (Real.pi / 7))).trans_eq
    (by field_simp)

theorem alpha_packing_equality {G : Graph} (he : (G.alpha : ℝ) = G.kappa) :
    ∀ f ∈ spectrum, ∀ H : Graph, f (G.lex H) = f G * f H := by
  intro f hf H
  have fs : IsSpectral f := hf
  have hc : G.capacity = f G :=
    (fs.capacity_le G).antisymm ((spectral_le_packing fs G).trans (he ▸ G.alpha_le_capacity))
  have h := spectral_sandwich fs G H
  rw [hc] at h
  exact h.2.antisymm h.1

end GraphSpectrum
