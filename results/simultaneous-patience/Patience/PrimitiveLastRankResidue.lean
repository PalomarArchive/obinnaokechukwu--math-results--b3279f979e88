module
public import Patience.PrimitiveMarginal
public import Patience.PrimitiveIID
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
/-! # Residue counts in the final finite alphabet
The only error is the single partial period at the end of [0,H). -/
open Finset
open scoped BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw

@[expose] public noncomputable def push {a b : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (f : a → b) : FiniteLaw b where
  weight z := μ.prob (fun i => f i=z)
  nonneg z := by classical exact sum_nonneg fun _ _ => by split <;> simp [μ.nonneg]
  total := by classical simp only [FiniteLaw.prob]; rw [sum_comm]; simp [μ.total]

@[expose] public noncomputable def residueLaw (p H : ℕ) [NeZero p] (hH : 0<H) : FiniteLaw (ZMod p) :=
  push (uniformFin H hH) (fun x => (x.val : ZMod p))

/-- Each residue occurs either floor(H/p) or floor(H/p)+1 times. -/
public theorem residue_count {H p : ℕ} [NeZero p] (z : ZMod p) :
    let S := Finset.univ.filter (fun x : Fin H => (x.val : ZMod p)=z)
    H/p≤S.card ∧ S.card≤H/p+1 := by
  classical
  intro S
  have hp : 0<p := NeZero.pos p
  have hz : z.val<p := ZMod.val_lt z
  let f (t : Fin (H/p)) : S := by
    have hm := (Nat.mul_le_mul_right p (by omega : t.val+1≤H/p)).trans (Nat.div_mul_le_self H p)
    refine ⟨⟨z.val+t.val*p,by nlinarith⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp
  have hf : Function.Injective f := by
    intro i j he; have eq := congrArg (fun x : S => x.val.val) he
    change z.val+i.val*p=z.val+j.val*p at eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel eq))
  let g (x : S) : Fin (H/p+1) := ⟨x.val.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩
  have hg : Function.Injective g := by
    intro i j he
    have hd := congrArg Fin.val he
    change i.val.val/p=j.val.val/p at hd
    have hi := congrArg ZMod.val (mem_filter.mp i.property).2
    have hj := congrArg ZMod.val (mem_filter.mp j.property).2
    rw [ZMod.val_natCast] at hi hj
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.mod_add_div i.val.val p,← Nat.mod_add_div j.val.val p,hd,hi,hj]
  exact ⟨by simpa using Fintype.card_le_of_injective f hf,by simpa using Fintype.card_le_of_injective g hg⟩

/-- Upper point mass for one pivot and lower comparison with one complete
uniform residue period; neither presumes p divides H. -/
public theorem residue_atom {p H : ℕ} [NeZero p] (hH : 0<H) (z : ZMod p) :
    (1-(p:ℝ)/H)*(p:ℝ)⁻¹ ≤ (residueLaw p H hH).weight z ∧
    (residueLaw p H hH).weight z ≤ (p:ℝ)⁻¹+(H:ℝ)⁻¹ := by
  classical
  let S := Finset.univ.filter (fun x : Fin H => (x.val:ZMod p)=z)
  have he : (residueLaw p H hH).weight z=(S.card:ℝ)/(H:ℝ) := by
    simp only [residueLaw,push,FiniteLaw.prob,uniformFin]
    symm
    calc _ = ∑ _x ∈ S, (H:ℝ)⁻¹ := by simp [div_eq_mul_inv]
         _ = _ := by
           rw [show S=univ.filter (fun x : Fin H => (x.val:ZMod p)=z) from rfl,Finset.sum_filter]
           apply Finset.sum_congr rfl; intro x _; by_cases hx : (x.val:ZMod p)=z <;> simp [hx]
  obtain ⟨lo,hi⟩ := residue_count (H:=H) z
  have hp : 0<p := NeZero.pos p
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have lb : H ≤ (S.card+1)*p := by
    have hx := Nat.mod_add_div H p; have hm := Nat.mod_lt H hp
    have he' : H/p*p≤S.card*p := Nat.mul_le_mul_right p lo
    nlinarith
  have ub : S.card*p≤H+p :=
    (Nat.mul_le_mul_right p hi).trans (by nlinarith [Nat.div_mul_le_self H p])
  rw [he]
  have lb' : (H:ℝ)≤(S.card+1)*(p:ℝ) := by exact_mod_cast lb
  have ub' : (S.card:ℝ)*p≤H+p := by exact_mod_cast ub
  constructor <;> field_simp <;> nlinarith
end Patience.Primitive.LastRank
