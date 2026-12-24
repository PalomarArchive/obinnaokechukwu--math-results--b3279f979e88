module
public import Patience.PrimitiveGrid
public import Patience.EqualizerRankLower
public import Patience.ProfileLogs
public import Patience.LocalRateBounds
/-! # Explicit separate premises for the squared-logarithmic sharp estimate
Neither the short Hadamard order literature result nor the simultaneous
primitive large minor is a Lean axiom. The following are propositions with
their concrete mathematical contents exposed; downstream lemmas take proofs.
-/
@[expose] public section
namespace Patience.Sharp
open Matrix Real
noncomputable section

/-- A backward interval of logarithmic length contains a genuine normalized
Hadamard matrix. Binary length and the natural logarithm differ by constants. -/
def ShortOrders : Prop := ∃ D X : ℕ, ∀ x≥X, ∃ h, Orders.Available h ∧ h≤x ∧
    x-h≤D*Profile.widthLog x

/-- The single event required of the matrix in the primitive-minor lemma.
Both entry bounds and the gcd are on the very matrix whose first minor is
large. Exceptional columns may be any 65 positions, a harmless weakening
of the manuscript's final 65. -/
def PrimitiveInput : Prop := ∃ D : ℝ, 0≤D ∧ ∃ H : ℕ, ∀ h q : ℕ, H≤h → 0<h →
    Orders.Available h → 0<q → log (q:ℝ)≤h →
    ∃ (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1))),
      s.card≤65 ∧ Finset.univ.gcd (Primitive.minor B)=1 ∧
      (∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20) ∧
      (∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ)) ∧
      (B.submatrix id Fin.castSucc).det ≠ 0 ∧
      Upper.phi q h-D*log (2*h)*log (2*(h:ℝ)*q) ≤ log |((B.submatrix id Fin.castSucc).det:ℝ)|

/-- Push the actual primitive matrix through integral completion and binary
encoding. The maximum is attained, not a symbolic amplification hypothesis. -/
theorem amplifier_of_primitive {h q : ℕ} (hh : 0<h) (hq : 0<q) (V : ℝ)
    (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1))) (hs : s.card≤65)
    (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ))
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (a b : I),
      Fintype.card I ≤ h+1+66*(5+84*(Nat.log 2 (h*q)+1)) ∧ IsUnit A ∧
      IsPayoffGrid q (Conversion.realMatrix A) ∧
      (∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) ∧ 0 < |(Conversion.realMatrix A⁻¹) a b| ∧
      V≤log |(Conversion.realMatrix A⁻¹) a b| := by
  classical
  obtain ⟨I,fi,di,A,hc,hd,hg',i,hi⟩ := Primitive.grid_inverse_of_primitive hh hq B s hp hb hg
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun p : I×I => |A⁻¹ p.1 p.2|) Finset.univ_nonempty
  have hu := (Matrix.isUnit_iff_isUnit_det A).2 (hd ▸ isUnit_one)
  have hU := Matrix.isUnit_nonsing_inv_iff.mpr hu
  obtain ⟨j,hj⟩ : ∃ j, A⁻¹ i j ≠ 0 := by
    by_contra! hh'; exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hh')
  have hmax' (a b : I) : |A⁻¹ a b| ≤ |A⁻¹ p.1 p.2| := hmax (a,b) (Finset.mem_univ _)
  have hm : 1 ≤ |A⁻¹ p.1 p.2| := (Int.one_le_abs hj).trans (hmax' i j)
  have hm' : (1:ℝ)≤|(Conversion.realMatrix A⁻¹) p.1 p.2| := by change 1 ≤ |((A⁻¹ p.1 p.2:ℤ):ℝ)|; exact_mod_cast hm
  refine ⟨I,fi,di,A,p.1,p.2,hc.le.trans (Nat.add_le_add_left (Primitive.overhead_65 hh hq hs) _),
    hu,?_,hmax',zero_lt_one.trans_le hm',?_⟩
  · intro a b
    obtain ⟨h0,h1⟩ := hg' a b
    exact ⟨(A a b).toNat,by omega,by change ((A a b : ℤ):ℝ)=_; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩
  · by_cases hz : (B.submatrix id Fin.castSucc).det=0
    · simp [hz] at hv; exact hv.trans (log_nonneg hm')
    · refine hv.trans (log_le_log (abs_pos.mpr (by exact_mod_cast hz)) ?_)
      rw [←hi]; change |((A⁻¹ i i:ℤ):ℝ)| ≤ |((A⁻¹ p.1 p.2:ℤ):ℝ)|; exact_mod_cast hmax' i i
end
end Patience.Sharp
