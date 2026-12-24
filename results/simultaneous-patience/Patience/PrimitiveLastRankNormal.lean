module
public import Patience.PrimitiveLastRankPivot
/-! # Counting nonzero normals to a fixed modular prefix and its extension -/
open Matrix Finset Module
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
variable {p h : ℕ} [Fact p.Prime] {α : Type} [Fintype α]

public abbrev Kernel (A : Matrix (Fin h) α (ZMod p)) := LinearMap.ker (Aᵀ.mulVecLin)
public abbrev Normals (A : Matrix (Fin h) α (ZMod p)) := {w : Kernel A // w≠0}
public noncomputable instance kernelFintype (A : Matrix (Fin h) α (ZMod p)) : Fintype (Kernel A) := Fintype.ofFinite _
public noncomputable instance normalsFintype (A : Matrix (Fin h) α (ZMod p)) : Fintype (Normals A) := Fintype.ofFinite _
@[expose] public def append {f : ℕ} (A : Matrix (Fin h) α (ZMod p)) (x : Fin f → Fin h → ZMod p) :=
  fromCols A (Matrix.of fun i j => x j i)

public theorem normal_card (A : Matrix (Fin h) α (ZMod p)) :
    Fintype.card (Normals A) = p^(h-A.rank)-1 := by
  classical
  have hf := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,Module.finrank_pi,Fintype.card_fin] at hf
  change A.rank+finrank (ZMod p) (Kernel A)=h at hf
  let e := LinearEquiv.ofFinrankEq (R:=ZMod p) (Kernel A) (Fin (h-A.rank) → ZMod p)
    (by rw [Module.finrank_pi,Fintype.card_fin]; omega)
  have hc : Fintype.card (Kernel A)=p^(h-A.rank) := by simpa [ZMod.card] using Fintype.card_congr e.toEquiv
  change Fintype.card {w : Kernel A // w≠0}=_
  rw [←hc]; simp

omit [Fintype α] in
public theorem normal_split {f : ℕ} (A : Matrix (Fin h) α (ZMod p)) (x : Fin f → Fin h → ZMod p)
    (w : Fin h → ZMod p) : w∈Kernel (append A x) ↔ w∈Kernel A ∧ ∀ j,w ⬝ᵥ x j=0 := by
  simp only [Kernel,LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,append,vecMul_fromCols]
  constructor
  · intro hh; exact ⟨funext fun j => congrFun hh (.inl j),fun j => congrFun hh (.inr j)⟩
  · rintro ⟨ha,hx⟩; funext j; cases j with
    | inl j => exact congrFun ha j
    | inr j => exact hx j

/-- Counts the actual witnesses on a deficient draw. Nonzero scalings are
not charged as if they were disjoint failure events. -/
public theorem bad_witness_count {f : ℕ} (A : Matrix (Fin h) α (ZMod p)) (x : Fin f → Fin h → ZMod p)
    (bad : (append A x).rank<h) :
    p-1 ≤ (Finset.univ.filter (fun w : Normals A => ∀ j,w.val.val ⬝ᵥ x j=0)).card := by
  classical
  let M := append A x
  let S := Finset.univ.filter (fun w : Normals A => ∀ j,w.val.val ⬝ᵥ x j=0)
  let lift (w : Normals M) : S := by
    obtain ⟨ha,hx⟩ := (normal_split A x w.val.val).mp w.val.property
    let z : Kernel A := ⟨w.val.val,ha⟩
    have hn : z≠0 := fun he => w.property (Subtype.ext (congrArg (fun q : Kernel A => q.val) he))
    exact ⟨⟨z,hn⟩,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hi : Function.Injective lift := by
    intro i j he; apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : S => z.val.val.val) he
  have hpow : p≤p^(h-M.rank) := by
    have one : 1≤h-M.rank := Nat.sub_pos_of_lt bad
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.Prime.pos Fact.out) one
  have hh := Fintype.card_le_of_injective lift hi
  rw [normal_card,Fintype.card_coe] at hh
  exact (Nat.sub_le_sub_right hpow 1).trans hh
end Patience.Primitive.LastRank
