module
public import Patience.UpperFairGridTransfer
public import Patience.SimultaneousLimit

/-! # The actual stationary-strategy sets and costs in fixed-repeat games -/
open Matrix Set Filter
open scoped Matrix Topology
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [Fintype β]

/-- A common security level in the reachability game, tested against all
behavioral opponents. -/
@[expose] public def ReachAt (G : Game α β) (x : α→ℝ) (y : β→ℝ) (v : ℝ) : Prop :=
  ∃ (hx : IsMixed x) (hy : IsMixed y), (∀ z : Policy α β β,v≤eventualWin G (stationary x hx) z) ∧
    (∀ z : Policy α β α,eventualWin G z (stationary y hy)≤v)

@[expose] public noncomputable def gridRepeat {q : ℕ} (A : Matrix α β ℝ) (hq : 0<q) (ha : IsPayoffGrid q A)
    (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :=
  repeatGame (conditionalPayoff A q) (conditional_bounded A hq ha) ρ hρ hr

variable {q : ℕ} (A : Matrix α β ℝ) (hq : 0<q) (ha : IsPayoffGrid q A)
variable (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1)
public theorem gridRepeat_iff [Nonempty α] (x : α→ℝ) (y : β→ℝ) (v : ℝ) :
    ReachAt (gridRepeat A hq ha ρ hρ hr) x y (v/q) ↔ SaddleAt A x y v := by
  classical
  let G := gridRepeat A hq ha ρ hρ hr
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  constructor
  · rintro ⟨hx,hy,rx,cy⟩
    have hge : 0≤eventualWin G (stationary x hx) (stationary y hy) :=
      (winBy_mem _ _ _ 0 []).1.trans (winBy_le_eventual _ _ _ 0)
    have hv : 0≤v := by
      have hh := (le_div_iff₀ hq').mp (hge.trans (cy (stationary x hx))); simpa using hh
    have he := conditional_grid_strategies A hq ha hρ hr x y hx hy v hv
    exact ⟨hx,hy,he.1.mp rx,he.2.mp cy⟩
  · rintro ⟨hx,hy,rx,cy⟩
    let i := Classical.arbitrary α
    have hv : 0≤v := le_trans (Finset.sum_nonneg (fun j (_ : j∈Finset.univ) => mul_nonneg
      (show 0≤A i j by obtain ⟨a,_,h⟩ := ha i j; rw [h]; positivity) (hy.1 j))) (cy i)
    have he := conditional_grid_strategies A hq ha hρ hr x y hx hy v hv
    exact ⟨hx,hy,he.1.mpr rx,he.2.mpr cy⟩

@[expose] public def reachRows (G : Game α β) := {x | ∃ y v,ReachAt G x y v}
@[expose] public def reachCols (G : Game α β) := {y | ∃ x v,ReachAt G x y v}

public theorem gridRepeat_sets [Nonempty α] :
    reachRows (gridRepeat A hq ha ρ hρ hr)=optimalRows A ∧
    reachCols (gridRepeat A hq ha ρ hρ hr)=optimalCols A := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  constructor <;> ext a <;> constructor
  · rintro ⟨b,w,h⟩
    exact ⟨b,w*q,(gridRepeat_iff A hq ha ρ hρ hr _ _ _).1 (by simpa [hq'] using h)⟩
  · rintro ⟨b,v,h⟩; exact ⟨b,v/q,(gridRepeat_iff A hq ha ρ hρ hr _ _ _).2 h⟩
  · rintro ⟨b,w,h⟩
    exact ⟨b,w*q,(gridRepeat_iff A hq ha ρ hρ hr _ _ _).1 (by simpa [hq'] using h)⟩
  · rintro ⟨b,v,h⟩; exact ⟨b,v/q,(gridRepeat_iff A hq ha ρ hρ hr _ _ _).2 h⟩

@[expose] public noncomputable def reachRankCost (G : Game α β) (k : ℕ) :=
  min (sInf ((fun x => rankCost x k) '' reachRows G)) (sInf ((fun y => rankCost y k) '' reachCols G))

public theorem gridRepeat_cost [Nonempty α] (k : ℕ) :
    reachRankCost (gridRepeat A hq ha ρ hρ hr) k=gameRankCost A k := by
  obtain ⟨hh,hh'⟩ := gridRepeat_sets A hq ha ρ hρ hr
  simp only [reachRankCost,hh,hh',gameRankCost,rowRankInf,colRankInf]

/-- Maximum over actual conditional grid games; the transition denominator
need not be q. -/
@[expose] public noncomputable def repeatP (q k m n : ℕ) (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) :=
  (Finset.univ : Finset (Grid q m n)).sup' Finset.univ_nonempty (fun a =>
    reachRankCost (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr) k)

public theorem repeatP_eq {k m n : ℕ} [NeZero m] :
    repeatP q k m n hq ρ hρ hr=P q k m n := by simp only [repeatP,P,gridRepeat_cost]

public theorem repeatP_limit :
    Tendsto (fun n : ℕ => (repeatP q 1 n n hq ρ hρ hr)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) := by
  refine (simultaneous_patience_limit hq).2.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let _ : NeZero n := ⟨by omega⟩
  rw [repeatP_eq]; rfl
end Patience.Fair
