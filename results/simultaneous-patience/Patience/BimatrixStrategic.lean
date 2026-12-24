module
public import Patience.EqualizerBimatrix
public import Patience.Extremal

/-! # The two-action extension cannot be rescaled to a constant-sum game
This is the rectangular-difference argument of the manuscript's bimatrix
construction. Passive payoff additions depend only on the opponent's action. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Bimatrix

/-- The difference of opposite corners across two rows and two columns. -/
@[expose] public def rectangle {ι κ : Type*} (G : Matrix ι κ ℝ)
    (i i' : ι) (j j' : κ) : ℝ :=
  G i j + G i' j' - G i j' - G i' j

/-- An additive core with at least two actions cannot have a unique fully
mixed saddle: a pure maximizing row can replace the original row strategy. -/
public theorem core_has_nonzero_rectangle {ι : Type*} [Fintype ι] [Nontrivial ι]
    (G : Matrix ι ι ℝ) (hG : UniqueFull G) :
    ∃ i i' j j', rectangle G i i' j j' ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨x,y,v,hs,hx,_,hu⟩ := hG
  let a : ι := Classical.choice inferInstance
  let f (i : ι) := G i a
  let g (j : ι) := G a j - G a a
  have split (i j : ι) : G i j = f i + g j := by
    have h := hz i a j a
    unfold rectangle at h
    dsimp [f,g]; linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (k j : ι) : G k j ≤ G i j := by
    rw [split k j,split i j]
    linarith only [hi k (Finset.mem_univ k)]
  let p := Pi.single (M := fun _ : ι => ℝ) i 1
  have hp : IsMixed p := by
    refine ⟨fun k => ?_,?_⟩
    · by_cases h : k=i <;> simp [p,h]
    · simp [p]
  have hrow : RowGuarantee G p v := by
    intro j
    have hpay : (p ᵥ* G) j = G i j := by
      exact congrFun (Matrix.single_one_vecMul i G) j
    rw [hpay]
    refine (hs.2.2.1 j).trans ?_
    change ∑ k,x k*G k j ≤ G i j
    calc
      _ ≤ ∑ k,x k*G i j := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hmax k j) (hs.1.1 k))
      _ = G i j := by rw [← Finset.sum_mul,hs.1.2,one_mul]
  have hpx := (hu p y v ⟨hp,hs.2.1,hrow,hs.2.2.2⟩).1
  obtain ⟨k,hk⟩ := exists_ne i
  have hkx := hx k
  rw [← hpx] at hkx
  simp [p,hk] at hkx

/-- No positive playerwise rescaling and opponent-only payoff shifts can
turn the manuscript's extension of a nontrivial unique-full core into a
constant-sum game (and hence not into a zero-sum game either). -/
public theorem extension_not_constant_sum_equivalent {ι : Type*}
    [Fintype ι] [Nontrivial ι] (G : Matrix ι ι ℝ) (hG : UniqueFull G) :
    ¬ ∃ (a b : ℝ) (passiveRow passiveCol : Act ι → ℝ) (c : ℝ),
      0 < a ∧ 0 < b ∧
      ∀ i j, a * rowPay G i j + passiveRow j + (b * colPay G i j + passiveCol i) = c := by
  rintro ⟨a,b,u,w,c,ha,hb,h⟩
  obtain ⟨i,i',j,j',hd⟩ := core_has_nonzero_rectangle G hG
  have pair (k l : ι) :=
    h (Sum.inl k) (Sum.inl l)
  simp only [rowPay,colPay,Matrix.of_apply] at pair
  have hab : a=b := by
    have hmul : (a-b) * rectangle G i i' j j' = 0 := by
      unfold rectangle
      linear_combination (pair i j) + (pair i' j') - (pair i j') - (pair i' j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd)
  have extra (r s : Bool) := h (Sum.inr r) (Sum.inr s)
  have h00 := extra false false
  have h01 := extra false true
  have h10 := extra true false
  have h11 := extra true true
  norm_num [rowPay,colPay] at h00 h01 h10 h11
  linarith

end Patience.Bimatrix
