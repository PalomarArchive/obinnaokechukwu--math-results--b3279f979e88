module
public import Patience.TourMassWitness
public import Patience.UpperUniform

/-! # The least nonzero bias of an actual square grid game -/
open Matrix Real
open scoped Matrix BigOperators
namespace Patience.Bias
noncomputable section

/-- The unique saddle value of the given payoff; zero is an empty-game convention. -/
@[expose] public def value {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  classical
  exact if h : ∃ v, ∃ x y, SaddleAt G x y v then h.choose else 0

public theorem value_eq_of_saddle {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x y : Fin n → ℝ} {v : ℝ} (h : SaddleAt G x y v) : value G=v := by
  classical
  have he : ∃ w, ∃ a b, SaddleAt G a b w := ⟨v,x,y,h⟩
  obtain ⟨a,b,hab⟩ := he.choose_spec
  simp only [value, dite_eq_left he]
  exact saddle_value_unique hab h

/-- Absolute displacement from fairness in the manuscript's normalization. -/
@[expose] public def deviation {n : ℕ} (q : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) :=
  |2 * value G - (q : ℝ)|

/-- The finite positive-bias subfamily, without any support or uniqueness restriction. -/
@[expose] public def biasedGrid (q n : ℕ) : Finset (Grid q n n) := by
  classical
  exact Finset.univ.filter (fun G => 0 < deviation q (gridPayoff G))

/-- Least nonzero bias; zero only if the class is empty. -/
@[expose] public def Delta (q n : ℕ) : ℝ := by
  classical
  exact if h : (biasedGrid q n).Nonempty then
    (biasedGrid q n).inf' h (fun A => deviation q (gridPayoff A)) else 0

private theorem biasedGrid_nonempty {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    (biasedGrid q n).Nonempty := by
  classical
  let a : Fin n := ⟨0,hn⟩
  let p : Fin n → ℝ := Pi.single a 1
  have hp : IsMixed p := ⟨by intro t; by_cases ht : a=t <;> simp [p,ht,Ne.symm], by simp [p]⟩
  let G : Grid q n n := fun _ _ => 0
  have hg : gridPayoff G = 0 := by ext i j; simp [gridPayoff,G]
  have hv : SaddleAt (gridPayoff G) p p 0 := by
    rw [hg]
    exact ⟨hp,hp,by simp [RowGuarantee],by simp [ColGuarantee]⟩
  refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [deviation,value_eq_of_saddle hv]
  simpa using (show (0:ℝ)<q by exact_mod_cast hq)

/-- The minimum is actually achieved by a positively biased game. -/
public theorem Delta_attained {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    ∃ G : Grid q n n, 0 < deviation q (gridPayoff G) ∧ Delta q n = deviation q (gridPayoff G) := by
  classical
  obtain ⟨G,hG,h⟩ := Finset.exists_mem_eq_inf' (biasedGrid_nonempty hq hn)
    (fun A => deviation q (gridPayoff A))
  exact ⟨G,(Finset.mem_filter.mp hG).2,by simpa [Delta,biasedGrid_nonempty hq hn] using h⟩

public theorem Delta_le_deviation {q n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsPayoffGrid q G) (hb : 0 < deviation q G) : Delta q n ≤ deviation q G := by
  classical
  obtain ⟨A,rfl⟩ := exists_gridPayoff_eq hg
  have hm : A ∈ biasedGrid q n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have he : (biasedGrid q n).Nonempty := ⟨A,hm⟩
  simp only [Delta,dite_eq_left he]
  exact Finset.inf'_le (fun B => deviation q (gridPayoff B)) hm

/-- The denominator from the actual vertex bound clears the actual game value.
A nonzero integer numerator of the bias has absolute value at least one. -/
public theorem height_inv_le_deviation {q n : ℕ} (hn : 0 < n)
    (G : Grid q n n) (hb : 0 < deviation q (gridPayoff G)) :
    (Upper.heightBound q n)⁻¹ ≤ deviation q (gridPayoff G) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => (G i j).val
  have he : B.map (fun z : ℤ => (z : ℝ)) = gridPayoff G := by
    ext i j
    change (((G i j).val : ℤ) : ℝ) = ((G i j).val : ℝ)
    exact Int.cast_natCast _
  have hg (i j : Fin n) : (B i j : ℝ) ∈ Set.Icc 0 (q:ℝ) := by
    have hi := Nat.le_of_lt_succ (G i j).isLt
    exact ⟨by dsimp [B]; positivity,by dsimp [B]; exact_mod_cast hi⟩
  obtain ⟨x,y,v,hs,vert,_⟩ := Upper.exists_vertex_saddle B (q:ℤ) (by positivity) (by simpa using hg)
  rw [he] at hs
  obtain ⟨d,hd,hH,⟨z,hz⟩,_⟩ := vert.2.1
  simp only [Fintype.card_fin,min_self,Int.cast_natCast] at hH
  rw [deviation,value_eq_of_saddle hs] at hb ⊢
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hnum : ((2*z-(q:ℤ)*d : ℤ):ℝ) = (d:ℝ)*(2*v-q) := by
    push_cast; rw [← hz]; ring
  have hnz : 2*z-(q:ℤ)*d ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at hnum
    exact (abs_pos.mp hb) ((mul_eq_zero.mp hnum.symm).resolve_left hd'.ne')
  have h1 : (1:ℝ)≤|((2*z-(q:ℤ)*d:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hnz
  rw [hnum,abs_mul,abs_of_pos hd'] at h1
  exact (inv_le_inv₀ (hd'.trans_le hH) hd').2 hH |>.trans
    (by rw [← one_div,div_le_iff₀ hd']; simpa [mul_comm] using h1)

public theorem height_inv_le_Delta {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    (Upper.heightBound q n)⁻¹ ≤ Delta q n := by
  obtain ⟨G,hG,he⟩ := Delta_attained hq hn
  exact he ▸ height_inv_le_deviation hn G hG

public theorem Delta_pos {q n : ℕ} (hq : 0 < q) (hn : 0 < n) : 0 < Delta q n := by
  obtain ⟨G,hG,he⟩ := Delta_attained hq hn
  exact he ▸ hG

public theorem Delta_inv_le_height {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    (Delta q n)⁻¹ ≤ Upper.heightBound q n := by
  have hh : 0 < Upper.heightBound q n := by unfold Upper.heightBound; positivity
  exact inv_inv (Upper.heightBound q n) ▸
    (inv_le_inv₀ (Delta_pos hq hn) (inv_pos.mpr hh)).2 (height_inv_le_Delta hq hn)

/-- Transfer the manuscript's exact midpoint formula for a concrete saddle. -/
public theorem mass_le_Delta_inv {q n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x y : Fin n → ℝ} {v L : ℝ} (hg : IsPayoffGrid q G) (hs : SaddleAt G x y v)
    (hL : 0 < L) (hmid : 2*v-(q:ℝ)=L⁻¹) (hq : 0 < q) (hn : 0 < n) :
    L ≤ (Delta q n)⁻¹ := by
  have he : deviation q G = L⁻¹ := by rw [deviation,value_eq_of_saddle hs,hmid,abs_of_pos (inv_pos.mpr hL)]
  have hb : Delta q n ≤ L⁻¹ := he ▸ Delta_le_deviation hg (he ▸ inv_pos.mpr hL)
  exact inv_inv L ▸ (inv_le_inv₀ (inv_pos.mpr hL) (Delta_pos hq hn)).2 hb

public theorem tour_le_Delta_inv {q n r : ℕ} (hq : 0 < q) (hr : 4 ≤ r)
    (ha : Orders.Available r) (hfit : r^2+r+3≤n) :
    ((q:ℝ)*r/2)^(r*(r-1)-1) ≤ (Delta q n)⁻¹ := by
  obtain ⟨G,hG,hbound⟩ := exists_tour_mass_game hr ha hq hfit
  exact hbound.trans (mass_le_Delta_inv hG.grid hG.saddle hG.mass_pos hG.midpoint.symm hq (by omega))
end
end Patience.Bias
