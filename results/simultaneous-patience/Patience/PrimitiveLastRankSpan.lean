module
public import Patience.PrimitiveLastRankUniform
/-! # A fresh wide column meets a fixed proper modular column span -/
open Matrix Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw
public theorem event_mono {a : Type} [Fintype a] (μ : FiniteLaw a) {S T : a → Prop}
    (h : ∀ x,S x → T x) : μ.prob S ≤ μ.prob T := by
  classical
  unfold prob; apply sum_le_sum; intro x _
  by_cases hs : S x
  · simp [hs,h x hs]
  · by_cases ht : T x <;> simp [hs,ht,μ.nonneg]

/-- No large-prime divisor is conditioned on a future column: for each fixed proper
span this uses a nonzero *actual* normal and the fresh column's original law. -/
public theorem wide_span {p H h : ℕ} [Fact p.Prime] {α : Type} [Fintype α]
    (hH : 0<H) (P : Matrix (Fin h) α (ZMod p)) (hp : P.rank<h) :
    (independent (fun _ : Fin h => uniformFin H hH)).prob
      (fun x => (fun i => ((x i).val:ZMod p)) ∈ LinearMap.range P.mulVecLin)
      ≤ (p:ℝ)⁻¹+(H:ℝ)⁻¹ := by
  have hp' : 1<p := Nat.Prime.one_lt Fact.out
  have hpow := Nat.pow_le_pow_right (by omega : 0<p) (show 1≤h-P.rank by omega)
  rw [pow_one] at hpow
  have hn : 0<Fintype.card (Normals P) := by rw [normal_card]; omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hn
  refine (event_mono _ (S:=fun x => _ ∈ LinearMap.range P.mulVecLin)
    (T:=fun x => w.val.val ⬝ᵥ (fun i => ((x i).val:ZMod p))=0) ?_).trans
    (wide_pivot hH w.val.val (fun hx => w.property (Subtype.ext hx)) 0)
  rintro x ⟨a,ha⟩
  have he : w.val.val ᵥ* P=0 := by
    have hh:=w.val.property
    simpa only [Kernel,LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose] using hh
  rw [←ha,mulVecLin_apply,dotProduct_mulVec,he,zero_dotProduct]
end Patience.Primitive.LastRank
