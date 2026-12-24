module
public import Patience.ButsonMajorHarperHeight
public import Patience.ButsonMajorHarperZeroResidue

/-! # Select both edges of the short positive Perron shift

The compact zero set contains all zeros that can occur in Montgomery–
Vaughan's local disk along the horizontal and left sides. We choose
both sides at positive separation from that actual set. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set
open scoped Complex
noncomputable section

theorem smoothHarperParameter_separated {ι : Type*} (S : Finset ι) (v : ι→ℝ)
    {a b : ℝ} (hab : a<b) :
    ∃ u : ℝ, u∈Set.Ioo a b ∧ ∀ w∈S,
      (b-a)/(3*((S.card:ℝ)+2)) ≤ |u-v w| := by
  let d := b-a
  have hd : 0<d := sub_pos.mpr hab
  obtain ⟨t,ht,ht₁,hT⟩ :=
    smoothHarperHeight_separated S (fun w => (v w-a)/d) 0
  refine ⟨a+d*t,⟨by linarith [mul_pos hd ht],?_⟩,?_⟩
  · have h := mul_lt_mul_of_pos_left (show t<1 by simpa using ht₁) hd
    unfold d at h
    linarith
  · intro w hw
    have h := mul_le_mul_of_nonneg_left (hT w hw) hd.le
    rw [← mul_div_assoc,mul_one,← abs_of_pos hd,← abs_mul] at h
    have he : d*(t-(v w-a)/d)=a+d*t-v w := by field_simp; ring
    simpa only [abs_of_pos hd,he] using h

/-- The actual two independently chosen parameters at the short positive
shift. Every nearby ordinary L-zero is included in S, with true
coordinate relative to τ. -/
theorem smoothHarperPositive_edges_separated {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (τ T : ℝ) :
    ∃ S : Finset ℂ,
      (∀ w, w∈S ↔ w.re∈Set.Icc (2/3) 1 ∧ w.im∈Set.Icc (-(T+2)) (T+2) ∧
        χ.LFunction (w+(τ:ℂ)*Complex.I)=0) ∧
      let Snear := S.filter (fun w => abs w.im∈Set.Icc (T-1) (T+2))
      ∃ H l : ℝ, H∈Set.Ioo T (T+1) ∧ l∈Set.Ioo (5/6) (11/12) ∧
        (∀ w∈Snear, 1/(3*((Snear.card:ℝ)+2)) ≤ abs (H - abs w.im)) ∧
        (∀ w∈S, (1/12)/(3*((S.card:ℝ)+2)) ≤ |l-w.re|) := by
  classical
  let K := (Set.Icc (2/3:ℝ) 1 ×ℂ Set.Icc (-(T+2)) (T+2))
  let S := (smoothHarperShiftedLFunction_zeros_finite χ hχ τ
    (show IsCompact K from isCompact_Icc.reProdIm isCompact_Icc)).toFinset
  have hS : ∀ w, w∈S ↔ w.re∈Set.Icc (2/3) 1 ∧ w.im∈Set.Icc (-(T+2)) (T+2) ∧
        χ.LFunction (w+(τ:ℂ)*Complex.I)=0 := by
    intro w
    simp [S,K,Complex.mem_reProdIm,and_assoc]
  let Snear := S.filter (fun w => abs w.im∈Set.Icc (T-1) (T+2))
  obtain ⟨H,hHt,hH₁,hH⟩ := smoothHarperHeight_separated Snear (fun w => |w.im|) T
  obtain ⟨l,hl,hlE⟩ := smoothHarperParameter_separated S (fun w => w.re)
    (show (5/6:ℝ)<11/12 by norm_num)
  refine ⟨S,hS,H,l,⟨hHt,hH₁⟩,hl,hH,?_⟩
  intro w hw
  convert hlE w hw using 1; norm_num

end
end Patience.Sharp
