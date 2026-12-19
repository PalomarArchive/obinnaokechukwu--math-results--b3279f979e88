module

public import GraphSpectrum.Codes
public import GraphSpectrum.SamplingBounds
public import GraphSpectrum.SamplingMoment

@[expose] public section

/-!
# Retaining a copy of a strong power

The comparison may identify vertices. Push all their retained weights
forward and expand the energy back over ordered source pairs before
averaging (Section 4, Steps 1, 2 and 4).
-/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace GraphSpectrum
namespace Sampling
variable {m n s t : ℕ}

def outer (G : Graph) (x : Word G.V m n t) : ((G.power n).copies t).V :=
  (x.1, fun i => (x.2 i).1)

def insertTags (G : Graph) (T : Tags G.V m n t)
    (u : ((G.power n).copies t).V) : Word G.V m n t :=
  (u.1, fun i => (u.2 i, T i (u.1, u.2 i)))

@[simp] theorem outer_insert (G : Graph) (T : Tags G.V m n t) (u : ((G.power n).copies t).V) :
    outer G (insertTags G T u) = u := rfl

theorem insert_outer (G : Graph) (T : Tags G.V m n t) (x : Word G.V m n t) :
    insertTags G T (outer G x) = x ↔ keep x T = 1 := by
  simp [insertTags, outer, Prod.ext_iff, funext_iff, keep]

private theorem keep_all (G : Graph) (T : Tags G.V m n t) (x : Word G.V m n t)
    (h : keep x T = 1) (i : Fin n) : T i (x.1, (x.2 i).1) = (x.2 i).2 := by
  have hf : ∀ j, T j (x.1, (x.2 j).1) = (x.2 j).2 := by simpa [keep] using h
  exact hf i

theorem keep_conf (G : Graph) (T : Tags G.V m n t) (x y : Word G.V m n t)
    (hx : keep x T = 1) (hy : keep y T = 1) :
    (((G.blowup m).power n).copies t).conf x y ↔
    ((G.power n).copies t).conf (outer G x) (outer G y) := by
  have h1 : (((G.blowup m).power n).copies t).conf x y ↔
      x.1 = y.1 ∧ ∀ i, (G.blowup m).conf (x.2 i) (y.2 i) :=
    (Graph.conf_copies (G := (G.blowup m).power n) x y).trans
      (and_congr_right fun _ => Graph.conf_power (G := G.blowup m) (n := n) x.2 y.2)
  have h2 : ((G.power n).copies t).conf (outer G x) (outer G y) ↔
      x.1 = y.1 ∧ ∀ i, G.conf (x.2 i).1 (y.2 i).1 :=
    (Graph.conf_copies (G := G.power n) (outer G x) (outer G y)).trans
      (and_congr_right fun _ => Graph.conf_power (G := G) (n := n) (outer G x).2 (outer G y).2)
  refine h1.trans ((and_congr_right fun e => forall_congr' fun i => ?_).trans h2.symm)
  rw [Graph.conf_blowup]
  constructor
  · exact fun h => h.elim Or.inr (fun he => .inl (congrArg Prod.fst he))
  · rintro (he|ha)
    · right
      apply Prod.ext he
      rw [← keep_all G T x hx i, ← keep_all G T y hy i, e, he]
    · exact .inl ha

theorem conf_compatible (G : Graph) (x y : Word G.V m n t)
    (h : (((G.blowup m).power n).copies t).conf x y) :
    compatible x y := by
  obtain ⟨he, hw⟩ := (Graph.conf_copies (G := (G.blowup m).power n) x y).mp h
  refine ⟨he, fun i e => ?_⟩
  rcases (Graph.conf_blowup (G := G) _ _).mp ((Graph.conf_power (G := G.blowup m) (n := n) x.2 y.2).mp hw i) with ha|ha
  · exact (ha.ne e).elim
  · exact congrArg Prod.snd ha

/-- Push forward along a completely arbitrary function, with no multiplicity loss. -/
def push (X J : Graph) (f : X.V → J.V) (b : X.V → ℝ) (u : J.V) : ℝ :=
  ∑ x with f x = u, b x

private theorem sum_push (X J : Graph) (f : X.V → J.V) (b : X.V → ℝ) (g : J.V → ℝ) :
    (∑ u, push X J f b u * g u) = ∑ x, b x * g (f x) := by
  rw [← sum_fiberwise univ f (fun x => b x * g (f x))]
  unfold push
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem energy_push (X J : Graph) (f : X.V → J.V) (b : X.V → ℝ) :
    energy J.graph (push X J f b) =
      ∑ x, b x * ∑ y, if J.conf (f x) (f y) then b y else 0 := by
  unfold energy
  rw [sum_push]
  refine sum_congr rfl fun x _ => congrArg (b x * ·) ?_
  refine Eq.trans ?_ ((sum_push X J f b (fun u => if J.conf (f x) u then 1 else 0)).trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    unfold Graph.conf
    split <;> simp [*]
  · refine sum_congr rfl fun y _ => ?_
    split <;> simp [*]

def retained (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ)
    (T : Tags G.V m n t) : ℝ := ∑ x, b x * keep (φ x) T

def collision (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ)
    (T : Tags G.V m n t) : ℝ :=
  ∑ x, b x * ∑ y ∈ rivals X (((G.blowup m).power n).copies t) φ x,
    b y * (keep (φ x) T * keep (φ y) T)

private theorem keep_cases {V : Type} (x : Word V m n t) (T : Tags V m n t) :
    keep x T = 0 ∨ keep x T = 1 := by
  unfold keep
  split <;> simp

theorem collision_eq_energy (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ)
    (T : Tags G.V m n t) :
    collision X G φ b T = energy ((G.power n).copies t).graph
      (push X ((G.power n).copies t) (fun x => outer G (φ x)) (fun x => b x * keep (φ x) T)) := by
  rw [energy_push]
  unfold collision rivals
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases keep_cases (φ x) T with hx|hx
  · simp [hx]
  rcases keep_cases (φ y) T with hy|hy
  · simp [hy]
  simp only [hx, hy, mul_one, keep_conf G T (φ x) (φ y) hx hy]

theorem retained_sq (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ)
    (hb : ∀ x, 0 ≤ b x) (T : Tags G.V m n t) :
    retained X G φ b T ^ 2 ≤ ((G.power n).copies t).alpha * collision X G φ b T := by
  rw [collision_eq_energy]
  let J := (G.power n).copies t
  let f := fun x => outer G (φ x)
  let c := fun x => b x * keep (φ x) T
  have hc (u : J.V) : 0 ≤ push X J f c u := by
    refine sum_nonneg fun x _ => mul_nonneg (hb x) ?_
    rcases keep_cases (φ x) T with h|h <;> simp [h]
  have hm : (∑ u, push X J f c u) = retained X G φ b T := sum_fiberwise univ f c
  rw [← hm]
  exact quadratic J.graph (push X J f c) hc

theorem mean (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ) :
    (𝔼 T, retained X G φ b T) = ∑ x, b x * (m : ℝ)⁻¹ ^ n := by
  unfold retained
  rw [expect_sum_comm]
  simp_rw [← mul_expect, keep_mean]

theorem collision_mean (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ) :
    (𝔼 T, collision X G φ b T) =
      ∑ x, (b x * (m : ℝ)⁻¹ ^ n) *
        ∑ y ∈ rivals X (((G.blowup m).power n).copies t) φ x,
          b y * (m : ℝ)⁻¹ ^ changes (φ x) (φ y) := by
  unfold collision
  rw [expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_expect, expect_sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have h := conf_compatible G (φ x) (φ y) (mem_filter.mp hy).2
  rw [← mul_expect, keep_joint (φ x) (φ y) h]
  ring
theorem average (X G : Graph) (φ : X.V → Word G.V m n t) (b : X.V → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hm : 0 < m) (L : ℝ)
    (hL : ∀ x, ∑ y ∈ rivals X (((G.blowup m).power n).copies t) φ x,
          b y * (m : ℝ)⁻¹ ^ changes (φ x) (φ y) ≤ L) :
    (𝔼 T, retained X G φ b T) ^ 2 ≤
      ((G.power n).copies t).alpha * L * (𝔼 T, retained X G φ b T) := by

  let M := retained X G φ b
  let Q := collision X G φ b
  let a : ℝ := ((G.power n).copies t).alpha
  have ha : 0 ≤ a := by unfold a; positivity
  have h₀ : (𝔼 T, M T) ^ 2 ≤ 𝔼 T, M T ^ 2 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa [Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ M (fun _ => (1 : ℝ))
  have h₁ : (𝔼 T, M T ^ 2) ≤ a * 𝔼 T, Q T := by
    rw [mul_expect]
    exact expect_le_expect fun T _ => retained_sq X G φ b hb T
  have h₂ : (𝔼 T, Q T) ≤ L * 𝔼 T, M T := by
    unfold Q M
    rw [collision_mean, mean, mul_sum]
    exact sum_le_sum fun x _ => by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (hL x) (mul_nonneg (hb x) (by positivity))
  exact h₀.trans (h₁.trans ((mul_le_mul_of_nonneg_left h₂ ha).trans_eq (mul_assoc _ _ _).symm))

/-- The expected retained mass of all s copies, equation (mean). -/
theorem mean_weight (F G : Graph) (w : F.V → ℝ)
    (φ : ((F.power n).copies s).V → Word G.V m n t) :
    (𝔼 T, retained ((F.power n).copies s) G φ (weight F s n w) T) =
    (s : ℝ) * (F.mass w / m)^n := by
  rw [mean, ← sum_mul, total_weight, div_pow, div_eq_mul_inv, inv_pow, mul_assoc]

end Sampling
open Sampling

/-- Lemma 4.1, with the same p and tag size in all coordinates. -/
theorem sampling (F G : Graph) (hF : Nonempty F.V) (_hG : Nonempty G.V) (w : F.V → ℝ)
    (hw : F.Feasible w) (hw' : 0 < F.mass w) {s t n m : ℕ}
    (hs : 0 < s) (_ht : 0 < t) (_hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    (h : (F.power n).copies s ≼ ((G.blowup m).power n).copies t) :
    (s : ℝ) * (F.mass w / m)^n ≤ (t : ℝ) * (G.power n).alpha *
      loss (F.localMass w) G.degreeMax m p ^ n := by
  -- The table argument works even for length zero or an empty target.
  obtain ⟨φ, hφ⟩ := h
  have hμ := ((hw.power n).copies s).nonneg
  have hL := interpolate (n := n) (s := s) (m := m) (t := t) F G w hw hF hm hp φ hφ
  have hh := average (n := n) (m := m) (t := t) ((F.power n).copies s) G φ
    (weight F s n w) hμ hm _ hL
  rw [mean_weight F G w (m := m) (t := t) (n := n) (s := s) φ, Graph.alpha_copies,
    Nat.cast_mul, sq] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

end GraphSpectrum
