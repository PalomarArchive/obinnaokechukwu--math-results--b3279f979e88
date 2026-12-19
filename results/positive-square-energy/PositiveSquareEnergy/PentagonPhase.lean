module

public import PositiveSquareEnergy.PentagonElimination

@[expose] public section

/-!
# The normalized phase of the two-pentagon family

In the proof of sharpness for `prop:two` each of the two non-real
factors lies in the open first quadrant. Their continuous arguments
sum to the graph phase with the prescribed normalization at infinity.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix Filter Topology Set MeasureTheory Real

variable (r : ℕ)

/-- The factor remaining after extracting tʳ and one pentagon determinant. -/
noncomputable def pentagonLeavesFactor (t : ℝ) : ℂ :=
  ((t : ℂ) + (r : ℂ) / t) * graphPhaseDet (cycleGraph 5) t + 2 * (pentagonQ t : ℂ)

/-- The contribution of the second factor to the real normalized phase. -/
noncomputable def pentagonExtraPhase (t : ℝ) : ℝ :=
  arctan (2 / (pentagonP t + 2 * pentagonQ t / (t + r / t)))

private theorem pentagonLeavesFactor_parts (t : ℝ) :
    (pentagonLeavesFactor r t).re = (t + r / t) * pentagonP t + 2 * pentagonQ t ∧
    (pentagonLeavesFactor r t).im = (t + r / t) * 2 := by
  have hc : (t : ℂ) + (r : ℂ) / t = ((t + r / t : ℝ) : ℂ) := by push_cast; rfl
  have hd : graphPhaseDet (cycleGraph 5) t = (pentagonP t : ℂ) + 2 * Complex.I :=
    det_phaseMatrix_pentagon t
  rw [pentagonLeavesFactor, hc, hd]
  generalize t + r / t = u
  generalize pentagonP t = p
  simp

theorem graphPhaseDet_pentagon_quadrant {t : ℝ} (ht : 0 < t) :
    0 < (graphPhaseDet (cycleGraph 5) t).re ∧ 0 < (graphPhaseDet (cycleGraph 5) t).im := by
  refine ⟨det_phaseMatrix_pentagon_re_pos ht, ?_⟩
  rw [graphPhaseDet, det_phaseMatrix_pentagon]
  generalize t ^ 5 + 5 * t ^ 3 + 5 * t = p
  simp

theorem pentagonLeavesFactor_quadrant {t : ℝ} (ht : 0 < t) :
    0 < (pentagonLeavesFactor r t).re ∧ 0 < (pentagonLeavesFactor r t).im := by
  obtain ⟨hre, him⟩ := pentagonLeavesFactor_parts r t
  rw [hre, him]
  have hp := pentagonP_pos ht
  have hq := pentagonQ_pos t
  constructor <;> positivity

theorem arg_pentagonLeavesFactor {t : ℝ} (ht : 0 < t) :
    (pentagonLeavesFactor r t).arg = pentagonExtraPhase r t := by
  have hre := (pentagonLeavesFactor_quadrant r ht).1
  rw [arg_eq_arctan_of_re_pos _ hre, pentagonExtraPhase]
  obtain ⟨hr, hi⟩ := pentagonLeavesFactor_parts r t
  rw [hr, hi]
  congr 1
  have hu : 0 < t + (r : ℝ) / t := by positivity
  rw [hr] at hre
  have hp := pentagonP_pos ht
  have hq := pentagonQ_pos t
  rw [div_eq_div_iff hre.ne' (by positivity)]
  field_simp

theorem pentagonExtraPhase_bounds {t : ℝ} (ht : 0 < t) :
    0 < pentagonExtraPhase r t ∧ pentagonExtraPhase r t < pentagonPhase t := by
  have hp := pentagonP_pos ht
  have hq := pentagonQ_pos t
  have hs : 0 < 2 * pentagonQ t / (t + r / t) := by positivity
  constructor
  · exact arctan_pos.mpr (by positivity)
  · exact arctan_strictMono (div_lt_div_of_pos_left (by norm_num) hp (lt_add_of_pos_right _ hs))

theorem continuousOn_pentagonExtraPhase :
    ContinuousOn (pentagonExtraPhase r) (Ioi 0) := by
  have hp : Continuous pentagonP := by unfold pentagonP; fun_prop
  have hq : Continuous (fun t => 2 * pentagonQ t) := by unfold pentagonQ; fun_prop
  have hu : ContinuousOn (fun t : ℝ => t + (r : ℝ) / t) (Ioi 0) :=
    continuousOn_id.add (continuousOn_const.div continuousOn_id fun _ ht => ne_of_gt ht)
  have hdiv := hq.continuousOn.div hu (by
    intro t ht
    have ht' : 0 < t := ht
    exact ne_of_gt (by positivity))
  refine continuous_arctan.comp_continuousOn
    (continuousOn_const.div (hp.continuousOn.add hdiv) ?_)
  intro t ht
  have ht' : 0 < t := ht
  have hpt := pentagonP_pos ht'
  have hqt := pentagonQ_pos t
  dsimp
  exact ne_of_gt (by positivity)

theorem tendsto_pentagonExtraPhase_atTop :
    Tendsto (pentagonExtraPhase r) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_graphPhase_atTop (cycleGraph 5)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (pentagonExtraPhase_bounds r ht).1.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (pentagonExtraPhase_bounds r ht).2.le.trans_eq (phase_pentagon ht).symm

/-- The phase identity holds on the entire positive ray for each number of leaves. -/
theorem graphPhase_pentagonLeaves {t : ℝ} (ht : 0 < t) :
    graphPhase (pentagonLeaves r) t = pentagonPhase t + pentagonExtraPhase r t := by
  have he : graphPhase (cycleGraph 5) t = pentagonPhase t := phase_pentagon ht
  rw [← he]
  refine phase_eq_of_continuousOn_arg _ ((pentagonLeaves r).isHermitian_adjMatrix ℂ)
    (θ := fun u => graphPhase (cycleGraph 5) u + pentagonExtraPhase r u)
    ((continuousOn_graphPhase _).add (continuousOn_pentagonExtraPhase r))
    (by
      have hl := (tendsto_graphPhase_atTop (cycleGraph 5)).add (tendsto_pentagonExtraPhase_atTop r)
      simpa only [add_zero] using hl) ?_ ht
  intro u hu
  change graphPhaseDet (pentagonLeaves r) u = (‖graphPhaseDet (pentagonLeaves r) u‖ : ℂ) * _
  have hd : graphPhaseDet (pentagonLeaves r) u =
      (u : ℂ) ^ r * graphPhaseDet (cycleGraph 5) u * pentagonLeavesFactor r u :=
    graphPhaseDet_pentagonLeaves r hu
  rw [hd, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    add_mul, Complex.exp_add, ← arg_pentagonLeavesFactor r hu]
  conv_lhs =>
    rw [graphPhaseDet_eq_norm_mul_exp (cycleGraph 5) hu,
      ← Complex.norm_mul_exp_arg_mul_I (pentagonLeavesFactor r u)]
  ring

theorem integrableOn_mul_pentagonExtraPhase :
    IntegrableOn (fun t => t * pentagonExtraPhase r t) (Ioi 0) := by
  refine ((integrableOn_mul_graphPhase (pentagonLeaves r)).sub
    integrableOn_mul_pentagonPhase).congr_fun ?_ measurableSet_Ioi
  intro t ht
  rw [Pi.sub_apply, graphPhase_pentagonLeaves r ht]
  ring

/-- The gap expressed using the two arguments and m = n + 1. -/
theorem graphPositiveEnergy_pentagonLeaves_sub_card :
    graphPositiveEnergy (pentagonLeaves r) -
        (Fintype.card (Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) : ℝ) =
      1 - 2 / π * ∫ t in Ioi (0 : ℝ), t * (pentagonPhase t + pentagonExtraPhase r t) := by
  have he : EqOn (fun t => t * graphPhase (pentagonLeaves r) t)
      (fun t => t * (pentagonPhase t + pentagonExtraPhase r t)) (Ioi 0) :=
    fun t ht => congrArg (t * ·) (graphPhase_pentagonLeaves r ht)
  rw [graphPositiveEnergy_eq_edges_sub_integral, setIntegral_congr_fun measurableSet_Ioi he,
    pentagonLeaves_card_edges, pentagonLeaves_card_vertices]
  push_cast
  ring

end PositiveSquareEnergy
