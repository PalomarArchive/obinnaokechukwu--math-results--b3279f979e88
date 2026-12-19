module

public import AdderBounds.ScoreFibre
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Score books of the two- and three-sender constructions -/
open Finset
namespace AdderBounds.Graph

def b2 : Fin 16 → ℕ := ![8,9,16,18,24,29,30,31,32,33,34,39,45,47,54,55]
def b3 : Fin 15 → ℕ := ![0,2,12,14,16,18,30,33,45,47,49,51,56,61,63]

def state2 : Fin 16 → Option Bool :=
  ![some false,some false,some false,some false,none,some true,some true,some true,
    some false,some false,some false,none,some true,some true,some true,some true]
def state3 : Fin 15 → Option (Bool × Bool) :=
  ![some (false,false),some (false,false),none,none,some (false,false),none,
    some (false,true),some (false,true),some (false,true),some (true,true),
    some (true,false),some (true,false),some (true,false),some (true,true),some (true,true)]

noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def score2 (d : E → Edge V) (z : Finset E → V → ℤ) :=
  univ.filter (fun y : E → Fin 16 =>
    scoreImage d (single ∘ state2 ∘ y) = z (observed (state2 ∘ y)))

def score3 (d : E → Edge V) :=
  univ.filter (fun y : E → Fin 15 => scoreImage d (centered ∘ state3 ∘ y) = 0)

theorem b2_state : ∀ x : Fin 16,
    ((state2 x).isSome = true ↔ b2 x ∉ ({24,39} : Finset ℕ)) ∧
    single (state2 x) = (if b2 x ∈ ({29,30,31,45,47,54,55} : Finset ℕ) then 1 else 0) := by decide +kernel
theorem b3_state : ∀ x : Fin 15,
    centered (state3 x) = (if b3 x ∈ ({47,61,63} : Finset ℕ) then 1 else
      if b3 x ∈ ({0,2,16} : Finset ℕ) then -1 else 0) := by decide +kernel
theorem b2_law : HasMixture state2 (7/8) := by
  intro g
  unfold oneMean
  norm_num [Fintype.sum_bool, Fin.sum_univ_succ, state2, Function.comp_def]
  ring

theorem b3_law : HasMixture state3 (4/5) := by
  intro g
  unfold oneMean
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, state3, Function.comp_def]
  ring

theorem score2_size (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    ∃ z, Q k (7/8) 1 ^ Fintype.card V ≤ ((score2 d z).card : ℝ) / 16 ^ Fintype.card E := by
  obtain ⟨z,hz⟩ := visible_fibre d state2 (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num) b2_law k hr
  refine ⟨z, ?_⟩
  simpa only [avg, sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, score2] using hz

theorem score3_size (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    Q k (4/5) 2 ^ Fintype.card V ≤ ((score3 d).card : ℝ) / 15 ^ Fintype.card E := by
  have hz := centered_fibre d state3 (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) b3_law k hr
  simpa only [avg, sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, score3] using hz

end
end AdderBounds.Graph
