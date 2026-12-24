module
public import Patience.UpperFairExact
public import Patience.EqualizerBorder

/-! # Fixed repeat probability: exact transfer against arbitrary histories

The matrix B gives the row win chance conditional on stopping. Both finite
matrices of transition probabilities therefore have a common repeat chance. -/
open Matrix Filter Patience
open scoped Matrix BigOperators Topology
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [Fintype β]

@[expose] public noncomputable def repeatGame (B : Matrix α β ℝ) (hB : ∀ i j, 0≤B i j ∧ B i j≤1)
    (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) : Game α β where
  win i j := B i j*(1-ρ)
  loss i j := (1-B i j)*(1-ρ)
  win_nn i j := mul_nonneg (hB i j).1 (sub_nonneg.mpr hr.le)
  loss_nn i j := mul_nonneg (sub_nonneg.mpr (hB i j).2) (sub_nonneg.mpr hr.le)
  sum_le i j := by linarith only [hρ,show B i j*(1-ρ)+(1-B i j)*(1-ρ)=1-ρ by ring]

variable (B : Matrix α β ℝ) (hB : ∀ i j,0≤B i j ∧ B i j≤1) {ρ : ℝ} (hρ : 0≤ρ) (hr : ρ<1)

omit [Fintype α] [Fintype β] in
public theorem repeat_game_chance (i : α) (j : β) :
    (repeatGame B hB ρ hρ hr).repeat i j=ρ := by dsimp [Game.repeat,repeatGame]; ring

public theorem repeat_game_stationary (x : α→ℝ) (y : β→ℝ) (hx : IsMixed x) (hy : IsMixed y) :
    eventualWin (repeatGame B hB ρ hρ hr) (stationary x hx) (stationary y hy)=mean x y B := by
  rw [eventual_stationary]
  change mean x y (fun i j => B i j*(1-ρ))/(mean x y (fun i j => B i j*(1-ρ)) +
    mean x y (fun i j => (1-B i j)*(1-ρ)))=_
  rw [mean_mul_const x y B,mean_mul_const x y (fun i j => 1-B i j),mean_sub x y (fun _ _ => 1) B,mean_const hx hy]
  apply (div_eq_iff (show mean x y B*(1-ρ)+(1-mean x y B)*(1-ρ)≠0 by
    have he : mean x y B*(1-ρ)+(1-mean x y B)*(1-ρ)=1-ρ := by ring
    rw [he]; linarith)).mpr
  ring

public theorem repeat_game_finite_bounds (x : Policy α β α) (y : Policy α β β) (u v : ℝ)
    (hu : ∀ h,u≤mean (x.play h) (y.play h) B) (hv : ∀ h,mean (x.play h) (y.play h) B≤v) :
    ∀ n h,u*(1-ρ^n) ≤ winBy (repeatGame B hB ρ hρ hr) x y n h ∧
      winBy (repeatGame B hB ρ hρ hr) x y n h ≤ v*(1-ρ^n) := by
  intro n; induction n with
  | zero => intro h; simp [winBy]
  | succ n ih =>
    intro h
    let G := repeatGame B hB ρ hρ hr
    have he (w : ℝ) : mean (x.play h) (y.play h) (fun i j => G.win i j+G.repeat i j*(w*(1-ρ^n))) =
        mean (x.play h) (y.play h) B*(1-ρ)+ρ*(w*(1-ρ^n)) := by
      rw [mean_add _ _ G.win (fun i j => G.repeat i j*(w*(1-ρ^n)))]; simp only [G,repeat_game_chance]
      rw [mean_const (x.mixed h) (y.mixed h)]
      change mean _ _ (fun i j => B i j*(1-ρ))+_=_
      rw [mean_mul_const _ _ B]
    constructor
    · calc u*(1-ρ^(n+1)) ≤ mean (x.play h) (y.play h) B*(1-ρ)+ρ*(u*(1-ρ^n)) := by
             rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_right (hu h) (sub_nonneg.mpr hr.le)]
           _ = _ := (he u).symm
           _ ≤ _ := mean_mono (x.mixed h) (y.mixed h) (fun i j => add_le_add_right (mul_le_mul_of_nonneg_left (ih ((i,j)::h)).1 (by change 0≤(repeatGame B hB ρ hρ hr).repeat _ _; rw [repeat_game_chance]; exact hρ)) _)
    · calc _ ≤ mean (x.play h) (y.play h) (fun i j => G.win i j+G.repeat i j*(v*(1-ρ^n))) :=
              mean_mono (x.mixed h) (y.mixed h) (fun i j => add_le_add_right (mul_le_mul_of_nonneg_left (ih ((i,j)::h)).2 (by change 0≤(repeatGame B hB ρ hρ hr).repeat _ _; rw [repeat_game_chance]; exact hρ)) _)
           _ = _ := he v
           _ ≤ v*(1-ρ^(n+1)) := by rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_right (hv h) (sub_nonneg.mpr hr.le)]

public theorem repeat_game_strategies (x : α→ℝ) (y : β→ℝ) (hx : IsMixed x) (hy : IsMixed y)
    {v : ℝ} (hv : 0≤v) :
    let G := repeatGame B hB ρ hρ hr
    ((∀ z : Policy α β β, v≤eventualWin G (stationary x hx) z) ↔ RowGuarantee B x v) ∧
    ((∀ z : Policy α β α, eventualWin G z (stationary y hy)≤v) ↔ ColGuarantee B y v) := by
  classical
  intro G
  constructor
  · constructor
    · intro h j; have hh := h (stationary (Pi.single j 1) (pureMixed j))
      rwa [repeat_game_stationary,mean_pure_col] at hh
    · intro h z
      have lo (a) : v≤mean x (z.play a) B := by
        rw [mean_by_cols]; calc v = ∑ j,z.play a j*v := by rw [←Finset.sum_mul,(z.mixed a).2,one_mul]
                                _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) ((z.mixed a).1 j)
      have hi (a) : mean x (z.play a) B≤1 := (mean_const hx (z.mixed a) 1) ▸ mean_mono hx (z.mixed a) (fun i j => (hB i j).2)
      have hb := repeat_game_finite_bounds B hB hρ hr (stationary x hx) z v 1 lo hi
      have ht : Tendsto (fun n : ℕ => v*(1-ρ^n)) atTop (𝓝 v) := by
        simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hr)).const_mul v
      exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds fun n => (hb n []).1.trans (winBy_le_eventual _ _ _ n)
  · constructor
    · intro h i; have hh := h (stationary (Pi.single i 1) (pureMixed i))
      rwa [repeat_game_stationary,mean_pure_row] at hh
    · intro h z
      have hi (a) : mean (z.play a) y B≤v := by
        rw [mean_by_rows]; calc _ ≤ ∑ i,z.play a i*v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) ((z.mixed a).1 i)
                                _ = v := by rw [←Finset.sum_mul,(z.mixed a).2,one_mul]
      have lo (a) : 0≤mean (z.play a) y B := mean_nonneg _ _ (z.mixed a) hy (fun i j => (hB i j).1)
      have hb := repeat_game_finite_bounds B hB hρ hr z (stationary y hy) 0 v lo hi
      exact eventual_le_of_winBy_le _ _ _ fun n => (hb n []).2.trans (mul_le_of_le_one_right hv (sub_le_self _ (pow_nonneg hρ _)))

end Patience.Fair
