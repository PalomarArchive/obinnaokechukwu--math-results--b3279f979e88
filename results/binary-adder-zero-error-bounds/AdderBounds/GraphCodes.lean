module

public import AdderBounds.SixBit
public import AdderBounds.Products

@[expose] public section

/-! # Two- and three-sender binary codes on arbitrary regular graphs
The estimates here precede the tree count and numerical rate evaluation.
The underlying graph is not assumed to have any lower bound on forests.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def growth (d : E → Edge V) (p : ℝ) := ∑ F ∈ forests d univ, p ^ F.card
def flat (y : E → Six) : Word (Fintype.card E * 6) (Fin 2) := fun j =>
  let p := finProdFinEquiv.symm j
  y ((Fintype.equivFin E).symm p.1) p.2

omit [DecidableEq E] in
private lemma recover (y : E → Six) (e : E) (i : Fin 6) :
    flat y (finProdFinEquiv (Fintype.equivFin E e, i)) = y e i := by
  simp [flat]

def sendA2 (d : E → Edge V) (x : FlagBook d two.active) :=
  flat fun e => bits6 (a2 (x.1 e) (flags x e))
def sendA3 (d : E → Edge V) (x : FlagBook d three.active) :=
  flat fun e => bits6 (a3 (x.1 e) (flags x e))
def sendB2 (d : E → Edge V) (z : Finset E → V → ℤ) (x : ↥(score2 d z)) :=
  flat fun e => bits6 (b2 (x.val e))
def sendB3 (d : E → Edge V) (x : ↥(score3 d)) :=
  flat fun e => bits6 (b3 (x.val e))
def sendC3 (x : E → Fin 4) := flat fun e => bits6 (c3 (x e))

theorem graph_two_inj (d : E → Edge V) (z : Finset E → V → ℤ) :
    Function.Injective (plus2 (sendA2 d) (sendB2 d z)) := by
  intro x y h
  have hu : (x.1,x.2,fun _ : E => ()) = (y.1,y.2,fun _ : E => ()) := by
    apply two_decoded d z
    funext e i
    have h' := congrFun h (finProdFinEquiv (Fintype.equivFin E e,i))
    simp only [plus2, sendA2, sendB2, recover] at h'
    exact h'
  exact congrArg (fun p : two.Input d (score2 d z) => (p.1,p.2.1)) hu

theorem graph_three_inj (d : E → Edge V) :
    Function.Injective (plus3 (sendA3 d) (sendB3 d) sendC3) := by
  intro x y h
  apply three_decoded d
  funext e i
  have h' := congrFun h (finProdFinEquiv (Fintype.equivFin E e,i))
  simp only [plus3, sendA3, sendB3, sendC3, recover] at h'
  exact h'

omit [DecidableEq V] [Fintype V] in
lemma growth_pos (d : E → Edge V) {p : ℝ} (hp : 0 ≤ p) : 0 < growth d p := by
  refine sum_pos' (fun _ _ => pow_nonneg hp _) ⟨∅, ?_, by simp⟩
  simp [forests, Acyclic]

lemma Q_pos (k ν : ℕ) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) : 0 < Q k β ν := by
  have hn := sub_nonneg.mpr hβ'
  have hc (j : ℕ) : 0 < central j := by
    unfold central binMass
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ _))) (by positivity)
  refine sum_pos' (fun i _ => mul_nonneg ?_ (central_nonneg _)) ⟨k, by simp, ?_⟩
  · positivity
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (pow_pos hβ _) (hc _)

private lemma estimate {a b m : ℕ} {A B F G : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hF : 0 < F) (hG : 0 < G)
    (hf : F ≤ (a : ℝ) / A^m) (hg : G ≤ (b : ℝ) / B^m) :
    0 < a*b ∧ (A*B)^m * (F*G) ≤ ((a*b : ℕ) : ℝ) := by
  have ha := (le_div_iff₀ (pow_pos hA m)).mp hf
  have hb := (le_div_iff₀ (pow_pos hB m)).mp hg
  have h : (A*B)^m * (F*G) ≤ ((a*b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_pow, mul_comm, mul_mul_mul_comm]
    exact mul_le_mul ha hb (mul_pos hG (pow_pos hB _)).le (Nat.cast_nonneg _)
  have hp := (mul_pos (pow_pos (mul_pos hA hB) m) (mul_pos hF hG)).trans_le h
  exact ⟨Nat.cast_pos.mp hp,h⟩

theorem graph_two (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    ∃ M : Books 2 (Fintype.card E * 6), ZeroError M ∧
      240 ^ Fintype.card E * (growth d (1/5) * Q k (7/8) 1 ^ Fintype.card V) ≤
        (Fintype.card (Message M) : ℝ) := by
  obtain ⟨z, hz⟩ := score2_size d k hr
  have ha : growth d (1/5) ≤
      (Fintype.card (FlagBook d two.active) : ℝ) / 15 ^ Fintype.card E := by
    simpa only [growth, two_fraction, Fintype.card_fin, Nat.cast_ofNat] using flag_size d two.active
  obtain ⟨hp, h⟩ := estimate (by norm_num : (0:ℝ) < 15) (by norm_num : (0:ℝ) < 16)
    (growth_pos d (by norm_num : (0:ℝ) ≤ 1/5)) (pow_pos (Q_pos k 1 (by norm_num) (by norm_num)) _)
    ha hz
  obtain ⟨M,hm,hc⟩ := binary2 _ _ (graph_two_inj d z) (by simpa only [Fintype.card_coe] using hp)
  refine ⟨M,hm,?_⟩
  rw [hc, Fintype.card_coe]
  rw [show (15:ℝ)*16 = 240 by norm_num] at h
  exact h

theorem graph_three (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    ∃ M : Books 3 (Fintype.card E * 6), ZeroError M ∧
      600 ^ Fintype.card E * (growth d (2/5) * Q k (4/5) 2 ^ Fintype.card V) ≤
        (Fintype.card (Message M) : ℝ) := by
  have ha : growth d (2/5) ≤
      (Fintype.card (FlagBook d three.active) : ℝ) / 10 ^ Fintype.card E := by
    simpa only [growth, three_fraction, Fintype.card_fin, Nat.cast_ofNat] using flag_size d three.active
  obtain ⟨hp, h⟩ := estimate (by norm_num : (0:ℝ) < 10) (by norm_num : (0:ℝ) < 15)
    (growth_pos d (by norm_num : (0:ℝ) ≤ 2/5)) (pow_pos (Q_pos k 2 (by norm_num) (by norm_num)) _)
    ha (score3_size d k hr)
  have h4 : Fintype.card (E → Fin 4) = 4 ^ Fintype.card E := by simp
  obtain ⟨M,hm,hc⟩ := binary3 _ _ _ (graph_three_inj d)
    (by rw [Fintype.card_coe, h4]; exact Nat.mul_pos hp (by positivity))
  refine ⟨M,hm,?_⟩
  rw [hc, Fintype.card_coe, h4, Nat.cast_mul _ ((4:ℕ)^_), Nat.cast_pow, Nat.cast_ofNat,
    show (600:ℝ) = 10*15*4 by norm_num, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end AdderBounds.Graph
