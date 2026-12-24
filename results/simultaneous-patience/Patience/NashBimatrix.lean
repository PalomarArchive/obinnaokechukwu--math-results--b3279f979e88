module
public import Patience.NashProduct
public import Patience.NashResponse
public import Patience.EqualizerBimatrixRates

/-! # Every finite binary bimatrix game contributes an actual equilibrium -/
open Matrix Finset
@[expose] public section
namespace Patience.Bimatrix
open Gametheory
noncomputable section

/-- Finite, nonempty square games with arbitrary real payoffs have a Nash
pair for the two independently maximizing players. -/
theorem nash_exists_square {n : ℕ} (hn : 0<n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x y,Nash A B x y := by
  let orders (_ : Bool) : ℕ+ := ⟨n,hn⟩
  let Z := Bool → finiteSimplex ℝ (Fin n)
  let F (s : Z) (i : Bool) : finiteSimplex ℝ (Fin n) := match i with
    | false => response (s false) (A *ᵥ (s true).1)
    | true => response (s true) ((s false).1 ᵥ* B)
  have hl (b : Bool) (k : Fin n) : Continuous (fun s : Z => (s b).1 k) :=
    (continuous_apply k).comp (continuous_subtypeVal.comp (continuous_apply b))
  have hF : Continuous F := by
    apply continuous_pi
    intro i; cases i
    · apply response_continuous (continuous_apply false)
      intro i
      change Continuous (fun z : Z => ∑ j,A i j*(z true).1 j)
      exact continuous_finsetSum _ fun j _ => (continuous_const (y:=A i j)).mul (hl true j)
    · apply response_continuous (continuous_apply true)
      intro j
      change Continuous (fun z : Z => ∑ i,(z false).1 i*B i j)
      exact continuous_finsetSum _ fun i _ => (hl false i).mul (continuous_const (y:=B i j))
  obtain ⟨s,hs⟩ := Brouwer_Product (card:=orders) F hF
  have hr : response (s false) (A *ᵥ (s true).1)=s false := congrFun hs false
  have hc : response (s true) ((s false).1 ᵥ* B)=s true := congrFun hs true
  exact ⟨(s false).1,(s true).1,(s false).2,(s true).2,_,_,
    best_of_response_fixed _ _ hr,best_of_response_fixed _ _ hc⟩

/-- No existence oracle remains for the finite binary extremum. -/
theorem binary_nash_existence : BinaryNashExistence :=
  fun _ hn A B => nash_exists_square hn (gridPayoff A) (gridPayoff B)

/-- The unrestricted flag ranges over every pair of binary payoff tables,
not just over a family assumed to contain them. -/
theorem all_binary_games_eligible {n : ℕ} (hn : 0<n) : family false n=Finset.univ :=
  unrestricted_family binary_nash_existence n hn

end
end Patience.Bimatrix
end
