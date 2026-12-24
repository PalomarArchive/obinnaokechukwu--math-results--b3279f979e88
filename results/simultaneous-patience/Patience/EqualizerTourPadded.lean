module
public import Patience.EqualizerTourGame
public import Patience.TourPadding
public import Patience.TourForward
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Padding and closing the Euler-game construction
The H-dependent selectors use only the first departure in each group.
The padding provides p extra minimum probabilities on both sides. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience.TourBorder
open Patience.Tour
public abbrev Pinned (k : ℕ) := (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1)
public abbrev Padded (k p : ℕ) := Pinned k ⊕ Fin p
public abbrev TourAction (k p : ℕ) := Action (Padded k p)

public theorem card_tourAction (k p : ℕ) : Fintype.card (TourAction k p)=(k+1)^2+(k+1)+p+3 := by
  simp only [TourAction,Action,Aux,Padded,Pinned,Fintype.card_option,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]; ring

@[expose] public def leftBits (k p : ℕ) : Padded k p → Bool :=
  Sum.elim (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => true)
@[expose] public noncomputable def rightBits {k : ℕ} (hk : 2 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (p : ℕ) : Padded k p → Bool :=
  Sum.elim (Sum.elim (fun x => decide (firstSign hk H x = 1)) (fun _ => false)) (fun _ => true)
private theorem rightBits_main {k : ℕ} (hk : 2 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hs : ∀ i j, H i j=1 ∨ H i j= -1)
    (p : ℕ) (x : Fin (k+1) × Fin (k+1)) :
    signVec (rightBits hk H p) (.inl (.inl x)) = firstSign hk H x := by
  have h : firstSign hk H x=1 ∨ firstSign hk H x= -1 := hs ..
  rcases h with h|h <;> norm_num [rightBits,signVec,bitEntry,h]

/-- Every field is about the actual game over the padded index set. -/
public structure TourOutcome {k p : ℕ} (q : ℝ) (G : Matrix (TourAction k p) (TourAction k p) ℝ)
    (x y : TourAction k p → ℝ) (Λ : ℝ) : Prop where
  positiveMass : 0 < Λ
  uniqueSaddle : ∀ x' y' u, SaddleAt G x' y' u ↔ x'=x ∧ y'=y ∧ 2*u-q=Λ⁻¹
  rowMin : ∀ i, Λ⁻¹ ≤ x i
  colMin : ∀ i, Λ⁻¹ ≤ y i
  rowUnits : ∃ E : Fin (p+1) ↪ TourAction k p, ∀ j, x (E j)=Λ⁻¹
  colUnits : ∃ E : Fin (p+1) ↪ TourAction k p, ∀ j, y (E j)=Λ⁻¹
  rowLarge : ∃ i, 1/4 ≤ x i
  colLarge : ∃ i, 1/4 ≤ y i

/-- Compose the actual verified forward system with a transposed solution,
then pad both by ones and apply the explicit border. -/
public theorem complete_of_backward {k : ℕ} (hk : 2 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
    (hc : ∀ i, H i 0=1) (hr : ∀ i, H 0 i=1) (hs : ∀ i j, H i j=1 ∨ H i j= -1)
    (q p : ℕ) (hq : 0 < q) (l : Pinned k → ℝ)
    (hl : (gridPinned H hg (q : ℝ))ᵀ *ᵥ l = Sum.elim (fun _ => -1) (fun _ => 1))
    (hmain : ∀ x, 1 ≤ firstSign hk H x*l (.inl x)) (hpin : ∀ g, l (.inr g) ≤ -1) :
    let G := game q (padded H hg q p) (leftBits k p) (rightBits hk H p)
    IsPayoffGrid q G ∧ ∃ x y Λ, (q*((k+1:ℕ):ℝ)/2)^((k+1)*k-1) ≤ Λ ∧ TourOutcome q G x y Λ := by
  intro G
  obtain ⟨f,hf,hm,hp,g,hgmax⟩ := grid_forward_signs hk H hg hc hr hs q (Nat.cast_nonneg _)
  let fp : Padded k p → ℝ := Sum.elim f (fun _ => 1)
  let lp : Padded k p → ℝ := Sum.elim l (fun _ => 1)
  let w := leftBits k p
  let v := rightBits hk H p
  let A := padded H hg (q : ℝ) p
  have hfor : A *ᵥ fp = signVec v := by
    change (fromBlocks _ _ _ _) *ᵥ Sum.elim f _ = _
    rw [fromBlocks_mulVec]; simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      zero_mulVec,add_zero,zero_add,one_mulVec,hf]
    funext i; rcases i with (x|g)|j
    · exact (rightBits_main hk H hs p x).symm
    · norm_num [signVec,v,rightBits,bitEntry]
    · norm_num [signVec,v,rightBits,bitEntry]
  have hback : Aᵀ *ᵥ lp = signVec w := by
    change (fromBlocks _ _ _ _)ᵀ *ᵥ Sum.elim l _ = _
    rw [fromBlocks_transpose,fromBlocks_mulVec]
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,transpose_zero,transpose_one,
      zero_mulVec,add_zero,zero_add,one_mulVec,hl]
    funext i; rcases i with (x|g)|j <;> norm_num [signVec,w,leftBits,bitEntry]
  have hsf (i : Padded k p) : 1 ≤ signVec w i*fp i := by
    rcases i with (x|g)|j <;> norm_num [signVec,w,leftBits,bitEntry,fp]
    · linarith [hm x]
    · exact hp g
  have hsl (i : Padded k p) : 1 ≤ signVec v i*lp i := by
    rcases i with (x|g)|j
    · rw [show signVec v (.inl (.inl x)) = _ from rightBits_main hk H hs p x]; exact hmain x
    · norm_num [v,lp,rightBits,signVec,bitEntry]; linarith [hpin g]
    · norm_num [v,lp,rightBits,signVec,bitEntry]
  have hgA : IsPayoffGrid q A := by
    intro i j; obtain ⟨n,hn⟩ := padded_grid H hg hc hs q hq p i j
    exact ⟨n,by omega,hn⟩
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro h; have h' := padded_det_abs H hg hc q p
    change |A.det| = 1 at h'; norm_num [h] at h'
  obtain ⟨gg,hle,hsad,hxmin,hymin,hxq,hyq⟩ := local_game q hq A hu hgA w v fp lp hfor hback hsf hsl
  let Λ := 4-1/(q : ℝ)+2*absMass fp
  have hrq : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hle' : |fp (.inl (.inr g))| ≤ Λ := coordinate_le_denominator _ hrq _ _
  have hLp : 0 < Λ := lt_of_lt_of_le (abs_pos.mpr (ne_of_gt (zero_lt_one.trans_le (hp g)))) hle'
  let E : Fin p ↪ Padded k p := ⟨Sum.inr,Sum.inr_injective⟩
  refine ⟨gg,_,_,Λ,?_,⟨hLp,hsad,hxmin.1,hymin.1,?_,?_,hxq,hyq⟩⟩
  · rw [length_eq] at hgmax
    exact hgmax.trans ((le_abs_self _).trans hle')
  · refine ⟨(finSuccEquiv p).toEmbedding.trans (unitSlots false E), fun j => ?_⟩
    change _ = (4-1/(q : ℝ)+2*absMass fp)⁻¹
    rw [hle]
    exact unitSlots_probability q v lp false E (fun _ => abs_one) ((finSuccEquiv p) j)
  · exact ⟨(finSuccEquiv p).toEmbedding.trans (unitSlots true E), fun j =>
      unitSlots_probability q w fp true E (fun _ => abs_one) ((finSuccEquiv p) j)⟩

end Patience.TourBorder
