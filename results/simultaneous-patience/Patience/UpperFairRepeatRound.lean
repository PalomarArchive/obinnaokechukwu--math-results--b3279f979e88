module
public import Patience.UpperFairRepeatFull
public import Patience.UpperFairWitness

/-! # Roundedness at rank one in the fixed-repeat model -/
open Matrix Set
open scoped Matrix ENNReal
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [Fintype β]
@[expose] public noncomputable def reachRoundCost (G : Game α β) : ℝ≥0∞ :=
  min (⨅ x : reachRows G,roundedness x.val) (⨅ y : reachCols G,roundedness y.val)

/-- The Boolean flag selects the unrestricted class or the unique fully mixed
subclass of the actual repeated game, before taking the supremum. -/
@[expose] public noncomputable def repeatRound (q n : ℕ) (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) (full : Bool) : ℝ≥0∞ :=
  ⨆ a : {a : Grid q n n // full=true → ReachFull (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr)},
    reachRoundCost (gridRepeat (gridPayoff a.val) hq (gridPayoff_isPayoffGrid a.val) ρ hρ hr)

public theorem repeat_round_bounds {q n : ℕ} [NeZero n] (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1) (full : Bool) :
    ENNReal.ofReal (Uq q n)≤repeatRound q n hq ρ hρ hr full ∧
    repeatRound q n hq ρ hρ hr full≤ENNReal.ofReal (Upper.heightBound q n) := by
  classical
  constructor
  · obtain ⟨a,ha,ha'⟩ := U_attained (fullGrid_nonempty (n:=n) hq) 1
    let G := gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr
    have hG : ReachFull G := (gridRepeat_full _ hq _ ρ hρ hr).2 ha
    let s : {a : Grid q n n // full=true → ReachFull (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr)} := ⟨a,fun _ => hG⟩
    apply le_trans _ (le_iSup (f:=fun t : {a : Grid q n n // full=true → ReachFull (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr)} =>
      reachRoundCost (gridRepeat (gridPayoff t.val) hq (gridPayoff_isPayoffGrid t.val) ρ hρ hr)) s)
    obtain ⟨hx,hy⟩ := gridRepeat_sets (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr
    change ENNReal.ofReal (U q 1 n) ≤ reachRoundCost G
    rw [ha']; apply le_min <;> apply le_iInf
    · rintro ⟨x,h⟩; change _ ≤ roundedness x
      have ho : x ∈ optimalRows (gridPayoff a) := hx ▸ h
      exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (rowRankInf_le ho 1))).trans (rankCost_le_roundedness _)
    · rintro ⟨y,h⟩; change _ ≤ roundedness y
      have ho : y ∈ optimalCols (gridPayoff a) := hy ▸ h
      exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (colRankInf_le ho 1))).trans (rankCost_le_roundedness _)
  · apply iSup_le
    rintro ⟨a,_⟩
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ((a i j).val : ℤ)
    have hgr : B.map (fun z : ℤ => (z:ℝ)) = gridPayoff a := by ext i j; simp [B,gridPayoff]
    have hG (i j : Fin n) : (B i j : ℝ)∈Icc 0 ((q:ℤ):ℝ) := by
      have hh := Nat.le_of_lt_succ (a i j).isLt
      simp only [B,of_apply,Int.cast_natCast,mem_Icc]; exact ⟨Nat.cast_nonneg _,by exact_mod_cast hh⟩
    obtain ⟨x,y,v,h,hx,_⟩ := Upper.exists_vertex_saddle B (q:ℤ) (by positivity) hG
    rw [hgr] at h
    obtain ⟨d,hd,hb,_,hc⟩ := hx.2.1
    have hr' := (gridRepeat_sets (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr).1
    have hx' : x ∈ reachRows (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr) :=
      hr'.symm ▸ (show x∈optimalRows (gridPayoff a) from ⟨y,v,h⟩)
    apply (min_le_left _ _).trans
    apply (iInf_le (fun t : reachRows (gridRepeat (gridPayoff a) hq (gridPayoff_isPayoffGrid a) ρ hρ hr) => roundedness t.val) ⟨x,hx'⟩).trans
    exact (roundedness_le x d hd hc).trans (ENNReal.ofReal_le_ofReal (by simpa [Fintype.card_fin] using hb))
end Patience.Fair
