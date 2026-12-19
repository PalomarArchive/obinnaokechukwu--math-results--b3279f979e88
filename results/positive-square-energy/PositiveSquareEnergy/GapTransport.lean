module

public import PositiveSquareEnergy.TwoCycles
public import PositiveSquareEnergy.GraphBridge
public import PositiveSquareEnergy.UnicyclicErasure

@[expose] public section

/-!
# Relabelling cycles and positive energy

The equivalences may change the universe of the finite vertex type.
The normalized determinant phase recovers the same real energy on both sides.
-/

namespace PositiveSquareEnergy

open SimpleGraph MeasureTheory

universe u v

variable {V : Type u} {W : Type v}

theorem ExactlyTwoCycles.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ExactlyTwoCycles G) (e : G ≃g H) : ExactlyTwoCycles H := by
  obtain ⟨E, F, hne, h⟩ := h
  refine ⟨Sym2.map e '' E, Sym2.map e '' F,
    fun he => hne (Set.image_injective.mpr (Sym2.map.injective e.injective) he), ?_⟩
  intro C
  constructor
  · intro hC
    have hinv : Sym2.map e '' (Sym2.map e.symm '' C) = C := by
      rw [Set.image_image]
      have hi : (fun z => Sym2.map e (Sym2.map e.symm z)) = id := by
        funext z
        obtain ⟨a, b⟩ := z
        simp
      rw [hi, Set.image_id]
    rcases (h _).mp (hC.map e.symm.toHom e.symm.injective) with he | he
    · exact Or.inl (hinv.symm.trans (congrArg (Set.image (Sym2.map e)) he))
    · exact Or.inr (hinv.symm.trans (congrArg (Set.image (Sym2.map e)) he))
  · rintro (rfl | rfl)
    · exact ((h E).mpr (Or.inl rfl)).map e.toHom e.injective
    · exact ((h F).mpr (Or.inr rfl)).map e.toHom e.injective

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ≃ V)

theorem graphPhase_comap_equiv {t : ℝ} (ht : 0 < t) :
    graphPhase (G.comap e) t = graphPhase G t := by
  refine phase_eq_of_continuousOn_arg _ ((G.comap e).isHermitian_adjMatrix ℂ)
    (continuousOn_graphPhase G) (tendsto_graphPhase_atTop G) ?_ ht
  intro x hx
  change graphPhaseDet (G.comap e) x = (‖graphPhaseDet (G.comap e) x‖ : ℂ) * _
  rw [← graphPhaseDet_comap_equiv G e x]
  exact graphPhaseDet_eq_norm_mul_exp G hx

theorem graphPositiveEnergy_comap_equiv :
    graphPositiveEnergy (G.comap e) = graphPositiveEnergy G := by
  rw [graphPositiveEnergy_eq_edges_sub_integral, graphPositiveEnergy_eq_edges_sub_integral,
    (Iso.comap e G).card_edgeFinset_eq]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
    congrArg (fun y => _ * y) (graphPhase_comap_equiv G e ht)

end PositiveSquareEnergy
