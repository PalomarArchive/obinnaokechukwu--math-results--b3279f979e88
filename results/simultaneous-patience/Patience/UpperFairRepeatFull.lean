module
public import Patience.UpperFairRepeatCosts

/-! # Unique full-support subclass in the fixed-repeat transfer -/
open Matrix Filter
open scoped Matrix Topology
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [Fintype β]
@[expose] public def ReachFull (G : Game α β) : Prop :=
  ∃ x y w,ReachAt G x y w ∧ (∀ i,0<x i) ∧ (∀ j,0<y j) ∧
    ∀ a b u,ReachAt G a b u → a=x ∧ b=y ∧ u=w

public theorem gridRepeat_full [Nonempty α] (A : Matrix α β ℝ) {q : ℕ} (hq : 0<q)
    (ha : IsPayoffGrid q A) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :
    ReachFull (gridRepeat A hq ha ρ hρ hr) ↔ UniqueFull A := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  let G := gridRepeat A hq ha ρ hρ hr
  have he (a : α→ℝ) (b : β→ℝ) (v : ℝ) : ReachAt G a b v ↔ SaddleAt A a b (v*q) := by
    simpa only [mul_div_cancel_right₀ _ hq'] using (gridRepeat_iff A hq ha ρ hρ hr a b (v*q))
  constructor
  · rintro ⟨x,y,w,h,hx,hy,hu⟩
    refine ⟨x,y,w*q,(he _ _ _).mp h,hx,hy,?_⟩
    intro a b v h'
    obtain ⟨ha',hb,hv⟩ := hu a b (v/q) ((gridRepeat_iff A hq ha ρ hρ hr _ _ _).2 h')
    exact ⟨ha',hb,(div_eq_iff hq').mp hv⟩
  · rintro ⟨x,y,w,h,hx,hy,hu⟩
    refine ⟨x,y,w/q,(gridRepeat_iff A hq ha ρ hρ hr _ _ _).2 h,hx,hy,?_⟩
    intro a b u h'
    obtain ⟨ha',hb,hu'⟩ := hu a b (u*q) ((he _ _ _).1 h')
    exact ⟨ha',hb,(eq_div_iff hq').mpr hu'⟩

@[expose] public noncomputable def repeatFullGrid (q n : ℕ) (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :
    Finset (Grid q n n) := by
  classical exact Finset.univ.filter fun a => ReachFull (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr)

public theorem repeatFullGrid_eq {q n : ℕ} [NeZero n] (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :
    repeatFullGrid q n hq ρ hρ hr=fullGrid q n := by
  classical
  ext a; simp [repeatFullGrid,gridRepeat_full]

@[expose] public noncomputable def repeatU (q k n : ℕ) (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) : ℝ := by
  classical exact if h : (repeatFullGrid q n hq ρ hρ hr).Nonempty then
    (repeatFullGrid q n hq ρ hρ hr).sup' h (fun a => reachRankCost (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr) k) else 0

public theorem repeatU_eq {q k n : ℕ} [NeZero n] (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :
    repeatU q k n hq ρ hρ hr=U q k n := by
  classical
  simp only [repeatU,U,repeatFullGrid_eq,gridRepeat_cost]

public theorem repeatU_limit {q : ℕ} (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :
    Tendsto (fun n : ℕ => (repeatU q 1 n hq ρ hρ hr)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) := by
  refine (simultaneous_patience_limit hq).1.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let _ : NeZero n := ⟨by omega⟩
  rw [repeatU_eq]; rfl
end Patience.Fair
