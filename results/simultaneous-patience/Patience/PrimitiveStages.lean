module
public import Patience.PrimitiveGuards
import all Patience.PrimitiveGuards
public import Patience.PrimitiveRatesSparse
public import Patience.PrimitiveRatesBinary
public import Patience.PrimitiveLastRankSpan

/-! # Conditional capture probabilities at every step of the actual experiment -/

namespace Patience.Primitive
open Matrix FiniteLaw Rates

public noncomputable abbrev sparseCount (h : ℕ) := h-turns h
public noncomputable abbrev binaryCount (h : ℕ) := turns h-64
public abbrev Stages (h : ℕ) := Phase (sparseCount h) (binaryCount h) 65

public theorem stage_sizes {h : ℕ} (hr : Room h) : 65≤turns h ∧ 2*turns h≤h ∧
    h/2≤sparseCount h ∧ sparseCount h+binaryCount h=h-64 ∧ sparseCount h+binaryCount h+65=h+1 := by
  have h1 : 100≤(turns h:ℝ) := by linarith [hr.lower,hr.logOne]
  have h2 : 2*(turns h:ℝ)≤h := by
    have hH : (1:ℝ)≤h := by exact_mod_cast (by have := hr.large; omega : 1≤h)
    have hs := Real.sqrt_le_sqrt (show (h:ℝ) ≤ (h:ℝ)^2 by nlinarith)
    rw [Real.sqrt_sq (Nat.cast_nonneg h)] at hs
    linarith [hr.space,Nat.cast_nonneg (α:=ℝ) (turns h)]
  have hc : 100≤turns h := by exact_mod_cast h1
  have hh : 2*turns h≤h := by exact_mod_cast h2
  dsimp [sparseCount,binaryCount]; omega

/-- Single common observable guard. Before the half-way point no support hypothesis
is required; a final wide loss is charged only if the old span is proper. -/
@[expose] public def stageGuard {h r : ℕ} (M : Matrix (Fin h) (Fin r) ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ (M.map (Int.castRingHom (ZMod p))).rank < h ∧
    (h/2≤r → normalOK M p (gap h))

/-- The probability tested by the stepwise charging rules, with the old integer
prefix and sole fresh sample separated. -/
@[expose] public noncomputable def capture {h q : ℕ} (hh : 0<h) (S : Fin h → Fin (sparseCount h) → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Stages h) (M : Matrix (Fin h) (Fin (timeOf j)) ℤ) (p : ℕ) : ℝ :=
  (independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)).prob
    (fun y => (fun i => (physicalColumn q S j y i : ZMod p)) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range)

public theorem sparse_capture {h q p : ℕ} (hr : Room h) (S : Fin h → Fin (sparseCount h) → Bool)
    (u : ℝ) (hu : 0<u) (hu' : u≤1/2) (hk : (2:ℝ)^44*Real.log h≤u*h)
    (j : Fin (sparseCount h)) (M : Matrix (Fin h) (Fin j.val) ℤ) (hg : stageGuard M p) :
    capture (q:=q) (by have := hr.large; omega : 0<h) S u hu.le (by linarith) (.inl j) M p ≤ ((h:ℝ)⁻¹)^20 := by
  let : Fact p.Prime := ⟨hg.1⟩
  let base : Fin h → ZMod p := fun i => if S i j then 0 else q
  let step : Fin h → ZMod p := fun i => if S i j then 1 else -1
  have hs i : step i ≠ 0 := by cases hz : S i j <;> simp [step,hz]
  have he (y : Fin h → Bool) (i : Fin h) :
      (physicalColumn (t:=binaryCount h) (f:=65) q S (.inl j) y i : ZMod p) =
      base i + if y i then step i else 0 := by
    cases hz : S i j <;> cases hy : y i <;> simp [physicalColumn,base,step,hz,hy,sub_eq_add_neg]
  change (bits (Fin h) u hu.le (by linarith)).prob (fun y => (fun i => (physicalColumn (t:=binaryCount h) (f:=65) q S (.inl j) y i : ZMod p)) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ _
  rw [prob_congr (bits (Fin h) u hu.le (by linarith))
    (F := fun y => (fun i => base i + if y i then step i else 0) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range)
    (fun y => by simp only [he])]
  by_cases hrj : j.val<h/2
  · exact (early_loss_bound _ (by omega : h/2+j.val≤h) base step hs u hu.le hu').trans
      (early_sparse hr hu.le hu' hk)
  · have hT := (stage_sizes hr).1
    have hj := j.isLt
    have hl := (bases_lower hr (d:=turns h) (by omega) le_rfl).1
    exact (supported_loss_bound _ (by dsimp [sparseCount] at hj; omega : turns h+j.val≤h)
      (fun v hv hk => hg.2.2 (by omega) v hv hk) hl (fun a ha => bases_budget (by omega) ha) base step hs u hu hu').trans
      (late_sparse hr hg.1.two_le hu.le hk)

public theorem binary_capture {h q p : ℕ} (hr : Room h) (S : Fin h → Fin (sparseCount h) → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Fin (binaryCount h))
    (M : Matrix (Fin h) (Fin (sparseCount h+j.val)) ℤ) (hg : stageGuard M p) :
    let d := h-(sparseCount h+j.val)
    capture (q:=q) (by have := hr.large; omega : 0<h) S u hu hu' (.inr (.inl j)) M p ≤
      (1/(p:ℝ)+Real.exp 1/Real.sqrt ((1/2:ℝ)*bases h d))^d := by
  intro d
  let : Fact p.Prime := ⟨hg.1⟩
  obtain ⟨hT,h2,hhalf,hs,_⟩ := stage_sizes hr
  have h1 : 0<d := by dsimp [d]; omega
  have hd : d≤turns h := by dsimp [d,sparseCount]; omega
  have hl := (bases_lower hr h1 hd).1
  have H := supported_loss_bound (M.map (Int.castRingHom (ZMod p))) (d:=d) (by dsimp [d]; omega)
    (fun v hv hk => hg.2.2 (by omega) v hv hk) hl (fun a ha => bases_budget h1 ha)
    (fun _ => (0:ZMod p)) (fun _ => (1:ZMod p)) (fun _ => one_ne_zero) (1/2) (by norm_num) le_rfl
  change (bits (Fin h) (1/2) (by norm_num) (by norm_num)).prob (fun y => (fun i => (physicalColumn (t:=binaryCount h) (f:=65) q S (.inr (.inl j)) y i : ZMod p)) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ _
  refine (prob_congr _ (F := fun y => (fun i => (0:ZMod p) + if y i then 1 else 0) ∈ (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ?_).le.trans H
  intro y
  have he (i : Fin h) : (physicalColumn (t:=binaryCount h) (f:=65) q S (.inr (.inl j)) y i : ZMod p) =
      (0 : ZMod p) + if y i then 1 else 0 := by cases hy : y i <;> simp [physicalColumn,hy]
  simp only [he]

public theorem binary_dimensions {h : ℕ} (hr : Room h) (j : Fin (binaryCount h)) :
    65 ≤ h-(sparseCount h+j.val) ∧ h-(sparseCount h+j.val) ≤ turns h := by
  obtain ⟨_,h2,_,hb,_⟩ := stage_sizes hr
  dsimp [sparseCount,binaryCount] at *; omega

end Patience.Primitive
