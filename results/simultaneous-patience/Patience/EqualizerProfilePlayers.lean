module
public import Patience.EqualizerProfileGame
public import Patience.UpperUniform

/-! # Individual strategy bounds at a unique full equilibrium -/
open Matrix
open scoped BigOperators
namespace Patience.Conversion
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- Both individual distributions, not merely their minimum, obey the finite
upper bound at a unique full saddle. Their minimum is the game cost. -/
public theorem individual_profile {q : ℕ} (hq : 0<q) {G : Matrix ι κ ℝ} (hg : IsPayoffGrid q G)
    (hu : UniqueFull G) (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) (hs : SaddleAt G x y v) (k : ℕ) :
    let N := min (Fintype.card ι) (Fintype.card κ)
    let d := N-(k+1)
    let upper := ((k+1:ℕ):ℝ)*(1+(d:ℝ)*Upper.minorBound q d)
    gameRankCost G (k+1) = min (rankCost x (k+1)) (rankCost y (k+1)) ∧
      rankCost x (k+1) ≤ upper ∧ rankCost y (k+1) ≤ upper := by
  classical
  choose a ha he using hg
  let A : Matrix ι κ ℤ := Matrix.of fun i j => (a i j:ℤ)
  have hA : A.map (fun z : ℤ => (z:ℝ)) = G := by
    ext i j; simpa [A] using (he i j).symm
  have hgrid (i j) : (A i j:ℝ) ∈ Set.Icc 0 ((q:ℤ):ℝ) := by
    change 0 ≤ ((a i j:ℤ):ℝ) ∧ ((a i j:ℤ):ℝ) ≤ ((q:ℤ):ℝ)
    exact ⟨by positivity, by exact_mod_cast ha i j⟩
  obtain ⟨z,w,t,hz,hb,hc⟩ := Upper.exists_vertex_saddle A q (by positivity) hgrid
  rw [hA] at hz
  obtain ⟨a,b,u,_,_,_,hun⟩ := hu
  obtain ⟨rfl,rfl,rfl⟩ := hun x y v hs
  obtain ⟨rfl,rfl,rfl⟩ := hun z w t hz
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  simp only [Int.cast_natCast] at hb hc
  exact ⟨gameRankCost_unique _ _ _ hs (fun z w t H => let hh := hun z w t H; ⟨hh.1,hh.2.1⟩) _,
    Upper.rankCost_le_of_vertexBounds hq' hb k,Upper.rankCost_le_of_vertexBounds hq' hc k⟩

end Patience.Conversion
