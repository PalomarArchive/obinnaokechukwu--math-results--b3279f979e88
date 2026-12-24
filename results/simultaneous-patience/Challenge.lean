module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Log

/-! # Simultaneous patience: definitions for the advertised results
The row player maximizes. The column player minimizes. At rank k, only the
positive masses count, and equal positive masses on distinct actions are
counted with their multiplicities. -/

@[expose] public section
noncomputable section
open Matrix Set Filter Real
open scoped Topology ENNReal
namespace SimultaneousPatience

variable {ι κ : Type*} [rowType : Fintype ι] [colType : Fintype κ]

/-- A probability distribution on a finite action set. -/
def Mixed (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i,p i=1

/-- A saddle at value v: both security inequalities hold against every pure reply. -/
def Saddle (G : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) : Prop :=
  Mixed x ∧ Mixed y ∧ (∀ j, v ≤ (x ᵥ* G) j) ∧ (∀ i, (G *ᵥ y) i ≤ v)

/-- The one-based reciprocal order statistic, zero if the positive support is too short. -/
def rankCost (p : ι → ℝ) (k : ℕ) : ℝ :=
  let s := Finset.univ.filter (fun i => 0 < p i)
  let l := (s.val.map p).sort (· ≤ ·)
  (Nat.casesOn (motive := fun _count => ℝ) k 0 (fun j => (l[j]?).getD 0))⁻¹

/-- Both infima are over all optimal distributions of the indicated player. -/
def gameCost (G : Matrix ι κ ℝ) (k : ℕ) : ℝ :=
  min (sInf ((fun x => rankCost x k) '' {x | ∃ y v,Saddle G x y v}))
      (sInf ((fun y => rankCost y k) '' {y | ∃ x v,Saddle G x y v}))

/-- A unique equilibrium in which each action of each player has strictly positive mass. -/
def UniqueFull (G : Matrix ι κ ℝ) : Prop :=
  ∃ x y v, Saddle G x y v ∧ (∀ i,0<x i) ∧ (∀ j,0<y j) ∧
    ∀ a b w,Saddle G a b w → a=x ∧ b=y ∧ w=v

/-- Integer payoff tables with entries between zero and q, inclusive. -/
abbrev Grid (q m n : ℕ) := Matrix (Fin m) (Fin n) (Fin (q+1))

/-- The same table as a real-valued payoff. -/
def payoff {q m n : ℕ} (A : Grid q m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ((A i j).val : ℝ)

/-- Rectangular maximum of the simultaneous cost at rank k. -/
def P (q k m n : ℕ) : ℝ :=
  (Finset.univ : Finset (Grid q m n)).sup' Finset.univ_nonempty (fun A => gameCost (payoff A) k)

/-- The finite class over which the square, unique fully mixed extremum is taken. -/
def fullGrid (q n : ℕ) : Finset (Grid q n n) := by
  classical exact Finset.univ.filter (fun A => UniqueFull (payoff A))

/-- Maximum in the unique fully mixed class. The empty-class convention is
irrelevant for positive q and n, since the identity game belongs to it. -/
def U (q k n : ℕ) : ℝ := by
  classical exact if h : (fullGrid q n).Nonempty then
    (fullGrid q n).sup' h (fun A => gameCost (payoff A) k) else 0

/-- Comparison at the effective dimension d; at d=0 this equals zero. -/
def phi (q : ℝ) (d : ℕ) : ℝ := (d:ℝ)*Real.log (q*√(d:ℝ)/2)

/-- The real matrix lies in the integer payoff grid. -/
def GridValued (q : ℕ) (G : Matrix ι κ ℝ) : Prop :=
  ∀ i j, ∃ z : ℕ, z ≤ q ∧ G i j = z


/-- An actual one-state reachability game: remaining mass repeats the state. -/
structure ReachGame (n : ℕ) where
  win : Matrix (Fin n) (Fin n) ℝ
  loss : Matrix (Fin n) (Fin n) ℝ
  win_nn : ∀ i j, 0 ≤ win i j
  loss_nn : ∀ i j, 0 ≤ loss i j
  sum_le : ∀ i j, win i j + loss i j ≤ 1

/-- The full public history, most recent joint action first. -/
abbrev History (n : ℕ) := List (Fin n × Fin n)

/-- A strategy can select its distribution afresh at every history. -/
abbrev Behavior (n : ℕ) := History n → Fin n → ℝ

/-- Probability of reaching win within a finite horizon, from any history. -/
def winBy {n : ℕ} (G : ReachGame n) (x y : Behavior n) (horizon : ℕ) : History n → ℝ :=
  Nat.rec (motive := fun _horizon => History n → ℝ) (fun _history => 0)
    (fun _horizon previous h => ∑ i, x h i * ∑ j, y h j *
      (G.win i j + (1-(G.win i j+G.loss i j))*previous ((i,j)::h))) horizon

/-- Plays that never reach win contribute zero. -/
def eventualWin {n : ℕ} (G : ReachGame n) (x y : Behavior n) : ℝ :=
  sSup (range fun horizon => winBy G x y horizon [])

/-- The exact stationary row guarantees one half against every adaptive column. -/
def halfRow {n : ℕ} (G : ReachGame n) (u : Fin n → ℝ) : Prop :=
  Mixed u ∧ ∀ y : Behavior n, (∀ h, Mixed (y h)) → 1/2 ≤ eventualWin G (fun _history => u) y

/-- The exact stationary column holds every adaptive row to at most one half. -/
def halfCol {n : ℕ} (G : ReachGame n) (v : Fin n → ℝ) : Prop :=
  Mixed v ∧ ∀ x : Behavior n, (∀ h, Mixed (x h)) → eventualWin G x (fun _history => v) ≤ 1/2

/-- Win/loss probabilities belong to the denominator-q transition grid, and both
players can guarantee one half with a stationary strategy. -/
def fairGrid {n : ℕ} (q : ℕ) (G : ReachGame n) : Prop :=
  (∀ i j, ∃ w l : ℕ, w+l ≤ q ∧ G.win i j=(w:ℝ)/q ∧ G.loss i j=(l:ℝ)/q) ∧
  (∃ u, halfRow G u) ∧ ∃ v, halfCol G v

/-- The roundedness is the smallest positive common integer denominator.
It is infinity when no common denominator exists. -/
def roundedness {n : ℕ} (u : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (d : {d : ℤ // 0<d ∧ ∀ i, ∃ z : ℤ, (d:ℝ)*u i=z}), ENNReal.ofReal (d.val:ℝ)

/-- Worst simultaneous cost: choose one fair game, then minimize over all
exact optimal stationary strategies of each player separately. -/
def fairWorst (q n : ℕ) (cost : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (G : {G : ReachGame n // fairGrid q G}),
    min (⨅ (u : {u : Fin n → ℝ // halfRow G.val u}), cost u.val)
        (⨅ (v : {v : Fin n → ℝ // halfCol G.val v}), cost v.val)

/-- Fair simultaneous patience. -/
def F (q n : ℕ) : ℝ≥0∞ := fairWorst q n (fun u => ENNReal.ofReal (rankCost u 1))
/-- Fair simultaneous roundedness. -/
def R (q n : ℕ) : ℝ≥0∞ := fairWorst q n roundedness

/-- The total weight of the yes votes in a Boolean ballot. -/
def yesWeight (w : ι → ℤ) (u : ι → Bool) : ℤ := ∑ i, if u i then w i else 0

/-- A competing representation may use any real quota, not only a majority quota. -/
def quotaRep (rule : (ι → Bool) → Prop) (w : ι → ℤ) (quota : ℝ) : Prop :=
  (∀ i, 0≤w i) ∧ ∀ u, rule u ↔ quota ≤ (yesWeight w u:ℝ)

/-- The named voter can change the outcome while all other votes stay fixed. -/
def pivotal (rule : (ι → Bool) → Prop) (j : ι) : Prop :=
  ∃ u v, u j=true ∧ v j=false ∧ (∀ i, i≠j → u i=v i) ∧ rule u ∧ ¬rule v

/-- The actual weighted rule is monotone, self-dual and pivotal at each voter;
its total weight is uniquely minimal against every integer representation. -/
def votingWeights (w : ι → ℤ) : Prop :=
  let rule := fun u => 0 < 2*yesWeight w u - ∑ i,w i
  (∀ u v, (∀ i, u i=true → v i=true) → rule u → rule v) ∧
  (∀ u, rule u ↔ ¬rule (fun i => !(u i))) ∧ (∀ j, pivotal rule j) ∧
  quotaRep rule w ((((∑ i,w i):ℤ):ℝ)/2) ∧
  ∀ z quota, quotaRep rule z quota →
    (∑ i,w i) ≤ ∑ i,z i ∧ ((∑ i,z i)=(∑ i,w i) → z=w)

/-- Largest uniquely minimizing total weight among such n-voter rules. -/
def W (n : ℕ) : ℕ :=
  sSup {a : ℕ | a=0 ∨ ∃ (V : Type) (_voters : Fintype V) (w : V → ℤ),
    Fintype.card V=n ∧ votingWeights w ∧ (∑ i,w i)=(a:ℤ)}

/-- The unsigned maximal minor indexed by the column deleted. -/
def deletionMinor {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (j : Fin (h+1)) : ℤ :=
  (B.submatrix id j.succAbove).det

/-- A best reply puts positive mass only on actions achieving the maximal payoff. -/
def bestReply {α : Type*} (p g : α → ℝ) (r : ℝ) : Prop :=
  (∀ i, g i ≤ r) ∧ ∀ i, 0<p i → g i=r

/-- Both players maximize their individual payoff tables. -/
def bimatrixNash (A B : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  Mixed x ∧ Mixed y ∧ ∃ r c, bestReply x (A *ᵥ y) r ∧ bestReply y (x ᵥ* B) c

/-- Infimum over the costs at actual Nash equilibria of the payoff pair. -/
def bimatrixCost (A B : Matrix ι κ ℝ) : ℝ :=
  sInf {t | ∃ x y, bimatrixNash A B x y ∧ t=min (rankCost x 1) (rankCost y 1)}

/-- Maximum over all binary payoff pairs, without an eligibility filter. -/
def binaryBimatrixWorst (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Grid 1 n n × Grid 1 n n)).sup' Finset.univ_nonempty
    (fun p => bimatrixCost (payoff p.1) (payoff p.2))

/-- The genuine finite maximum of absolute inverse entries in either grid class. -/
def inverseGridMax (unitOnly : Bool) (q m : ℕ) : ℝ :=
  sSup {x | ∃ (A : Grid q m m) (i j : Fin m), (payoff A).det ≠ 0 ∧
    (unitOnly = true → |(payoff A).det| = 1) ∧ x = |(payoff A)⁻¹ i j|}

/-- The unique saddle value (zero as the empty-game convention). -/
def saddleValue {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  classical exact if h : ∃ v, ∃ x y, Saddle G x y v then h.choose else 0

/-- Twice the absolute distance of the value from the middle of the payoff grid. -/
def biasDeviation {n : ℕ} (q : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  |2*saddleValue G-(q:ℝ)|

def biasedGrid (q n : ℕ) : Finset (Grid q n n) := by
  classical exact Finset.univ.filter (fun A => 0 < biasDeviation q (payoff A))

/-- The least nonzero bias among all square grid games, with no uniqueness restriction. -/
def Delta (q n : ℕ) : ℝ := by
  classical exact if h : (biasedGrid q n).Nonempty then
    (biasedGrid q n).inf' h (fun A => biasDeviation q (payoff A)) else 0

/-- The exact dyadic dimension, including the logarithmic reserve for the conversion. -/
def dyadicSize (z a : ℕ) : ℕ := 2^a + (20000+1000*z)*a

/-- Row payoffs in the explicit two-extra-action construction. -/
def extendedRow (G : Matrix ι ι ℝ) : Matrix (ι ⊕ Bool) (ι ⊕ Bool) ℝ :=
  fun i j => Sum.elim (fun u => Sum.elim (G u) (fun _unused => 0) j)
    (fun u => Sum.elim (fun _unused => 0) (fun v => if u=v then 1 else 0) j) i

/-- Column payoffs in the same construction. -/
def extendedCol (G : Matrix ι ι ℝ) : Matrix (ι ⊕ Bool) (ι ⊕ Bool) ℝ :=
  fun i j => Sum.elim (fun u => Sum.elim (fun v => 1-G u v) (fun b => if b=false then 1 else 0) j)
    (fun a => Sum.elim (fun _unused => if a=true then 1 else 0)
      (fun b => if a=false ∧ b=true then 1 else 0) j) i

/-- External number-theoretic input: the same power of the natural logarithm
bounds the prime factors of all three positive summands at every large integer. -/
def TernaryFriable : Prop :=
  ∃ κ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ a b c : ℕ, a+b+c=n ∧ ∀ u : ℕ, u ∈ [a,b,c] → 0<u ∧
      ∀ p : ℕ, p.Prime → p ∣ u → (p:ℝ) ≤ (Real.log n)^κ

/-- The optional restriction is unique fully mixed Nash and nonconstant total payoff. -/
def bimatrixFamily (restricted : Bool) (n : ℕ) : Finset (Grid 1 n n × Grid 1 n n) := by
  classical
  exact Finset.univ.filter (fun p =>
    let A := payoff p.1
    let B := payoff p.2
    (∃ x y, bimatrixNash A B x y) ∧ (restricted=true →
      (∃ x y, (∀ z w, bimatrixNash A B z w ↔ z=x ∧ w=y) ∧
        (∀ i, 0<x i) ∧ (∀ j, 0<y j)) ∧ ∃ i j k l, (A+B) i j ≠ (A+B) k l))

def restrictedBimatrixWorst (n : ℕ) : ℝ :=
  if h : (bimatrixFamily true n).Nonempty then
    (bimatrixFamily true n).sup' h (fun p => bimatrixCost (payoff p.1) (payoff p.2)) else 0

/-- All row strategies that occur in an actual saddle. -/
def optimalRows {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {p | ∃ q v, Saddle G p q v}

/-- All column strategies that occur in an actual saddle. -/
def optimalCols {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {q | ∃ p v, Saddle G p q v}

/-- Largest bit length of the actual individual reduced denominators. -/
def denominatorBits {n : ℕ} (p : Fin n → ℚ) : ℕ :=
  Finset.univ.sup (fun i => Nat.log 2 (p i).den + 1)

/-- Each player may optimize among all rational vectors that are real saddles. -/
def gameDenominatorBits {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let rows : Set (Fin n → ℚ) := {p | (fun i => (p i : ℝ)) ∈ optimalRows G}
  let cols : Set (Fin n → ℚ) := {p | (fun i => (p i : ℝ)) ∈ optimalCols G}
  min (sInf ((fun p => (denominatorBits p : ℝ)) '' rows))
      (sInf ((fun p => (denominatorBits p : ℝ)) '' cols))

/-- Maximum of the simultaneous denominator bit cost over all square grid games. -/
def worstDenominatorBits (q n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun A : Grid q n n => gameDenominatorBits (payoff A))

/-- The ratio of largest to least positive probability; rank one ignores zeros. -/
def probabilitySpread {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  sSup (Set.range p) * rankCost p 1

/-- Each player minimizes their own spread over the entire optimal-strategy set. -/
def gameSpread {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  min (sInf (probabilitySpread '' optimalRows G)) (sInf (probabilitySpread '' optimalCols G))

/-- Maximum of the simultaneous spread cost over all square grid games. -/
def worstSpread (q n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun A : Grid q n n => gameSpread (payoff A))

end SimultaneousPatience
end
end

open Filter Set
open scoped Topology
namespace SimultaneousPatience

/-- Sharp simultaneous patience limit for both classes, along every dimension. -/
public theorem simultaneous_patience_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ => (U q 1 n)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) ∧
    Tendsto (fun n : ℕ => (P q 1 n n)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) := by
  sorry

/-- A single constant and onset apply to all ranks, rectangle shapes, and
growing integer payoff alphabets bounded by a fixed power of N. -/
public theorem prescribed_rank_local_rate (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*N/(Real.log (2*N))^A := by
  sorry

/-- In the actual games both least masses are attained and equal precisely
twice the signed displacement of the value from the midpoint. -/
public theorem simultaneous_patience_midpoint {q : ℕ} (hq : 0<q) :
    ∃ (G : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (x y : (n : ℕ) → Fin n → ℝ) (v e : ℕ → ℝ),
      Tendsto (fun n : ℕ => e n/(n:ℝ)) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
        GridValued q (G n) ∧ UniqueFull (G n) ∧ Saddle (G n) (x n) (y n) (v n) ∧
        IsLeast (range (x n)) (2*v n-q) ∧ IsLeast (range (y n)) (2*v n-q) ∧
        2*v n-q = (2/((q:ℝ)*Real.sqrt n))^n*Real.exp (e n) := by
  sorry

/-- One square grid game works for every rank and both players simultaneously. -/
public theorem simultaneous_all_rank_profile {N q : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ}
    (hC : 0≤C) (hpoly : (q:ℝ)≤(N:ℝ)^C) :
    ∃ G : Matrix (Fin N) (Fin N) ℝ, GridValued q G ∧ UniqueFull G ∧
      ∀ (x y : Fin N → ℝ) (v : ℝ), Saddle G x y v → ∀ k : ℕ, 0<k → k≤N →
        |Real.log (rankCost x k)-((N-k:ℕ):ℝ)*Real.log ((q:ℝ)*Real.sqrt N/2)| ≤
          200*(C+1)*N*Real.log (Real.log (N:ℝ)) ∧
        |Real.log (rankCost y k)-((N-k:ℕ):ℝ)*Real.log ((q:ℝ)*Real.sqrt N/2)| ≤
          200*(C+1)*N*Real.log (Real.log (N:ℝ)) := by
  sorry

/-- The logarithmic fair patience and roundedness laws hold uniformly for
polynomially growing transition grids. -/
public theorem fair_logarithmic_law (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*N/(Real.log (2*N))^A := by
  sorry

/-- For fixed positive q, normalized roots of both actual fair extrema tend to √q. -/
public theorem fair_root_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun N : ℕ => (F q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) ∧
    Tendsto (fun N : ℕ => (R q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) := by
  sorry

/-- The maximum uniquely minimizing voting weight has normalized root limit one half. -/
public theorem voting_limit :
    Tendsto (fun n : ℕ => (W n:ℝ)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 (1/2:ℝ)) := by
  sorry

/-- The paper's primitive-matrix lemma for an arbitrary Hadamard sign table.
The wider alphabet is restricted to the literal last 65 columns. -/
public theorem primitive_matrix_of_sign_orth :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ H : ℕ, 65 ≤ H ∧ ∀ h q : ℕ, H ≤ h → 0 < q →
      Real.log (q : ℝ) ≤ h → ∀ S : Matrix (Fin h) (Fin h) ℤ,
      (∀ i j, S i j = 1 ∨ S i j = -1) → Matrix.transpose S * S = (h : ℤ) • 1 →
      ∃ B : Matrix (Fin h) (Fin (h + 1)) ℤ,
        Finset.univ.gcd (deletionMinor B) = 1 ∧
        (∀ j : Fin (h + 1), j.val < h - 64 → ∀ i, 0 ≤ B i j ∧ B i j ≤ (q : ℤ)) ∧
        (∀ j : Fin (h + 1), h - 64 ≤ j.val → ∀ i, 0 ≤ B i j ∧ B i j < (h : ℤ)^20) ∧
        (B.submatrix id Fin.castSucc).det ≠ 0 ∧
        phi q h - D * Real.log (h : ℝ) * Real.log ((h : ℝ) * q) ≤
          Real.log |((B.submatrix id Fin.castSucc).det : ℝ)| := by
  sorry

/-- The local logarithmic rate ranges over all binary bimatrix payoff pairs. -/
public theorem all_bimatrix_logarithmic_law (a : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (binaryBimatrixWorst n)-phi 1 n|≤K*n/(Real.log (2*(n:ℝ)))^a := by
  sorry

/-- Both literal inverse-grid maxima have the same uniform logarithmic rate. -/
public theorem inverse_grid_local_rate (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(m:ℝ)^C →
      ∀ unitOnly : Bool, |Real.log (inverseGridMax unitOnly q m)-phi q m| ≤
        K*m/(Real.log (2*m))^A := by
  sorry

/-- The unconditional normalized root limit of the least nonzero bias. -/
public theorem least_bias_root_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*(Delta q n)^(1/(n:ℝ))) atTop (𝓝 (2/(q:ℝ))) := by
  sorry

/-- The square rank-one error is log-squared on the exact dyadic sequence. -/
public theorem dyadic_sharp_rank_one {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℕ in atTop,
      let N := dyadicSize ⌈C⌉₊ a
      ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
        |Real.log (P q 1 N N)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
        |Real.log (U q 1 N)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

/-- Positive playerwise scaling and opponent-only shifts cannot make this extension constant-sum. -/
public theorem extension_not_constant_sum_equivalent {ι : Type} [Fintype ι] [Nontrivial ι]
    (G : Matrix ι ι ℝ) (hG : UniqueFull G) :
    ¬ ∃ (a b : ℝ) (passiveRow passiveCol : ι ⊕ Bool → ℝ) (c : ℝ), 0<a ∧ 0<b ∧
      ∀ i j, a*extendedRow G i j + passiveRow j + (b*extendedCol G i j + passiveCol i) = c := by
  sorry

/-- The all-size sharp prescribed-rank rate, conditional on the external additive theorem. -/
public theorem prescribed_rank_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

/-- Sharp fair patience and roundedness, conditional on the same external additive theorem. -/
public theorem fair_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 := by
  sorry

/-- This is the conditional version of the sharp least-bias law. See `bias_sharp` for the unconditional sharp logarithmic law. -/
public theorem bias_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log ((Delta q N)⁻¹)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

/-- Sharp uniquely minimizing voting weight, conditional on the external additive theorem. -/
public theorem voting_sharp_of_ternary (h : TernaryFriable) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, |Real.log (W N:ℝ)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

/-- Sharp bimatrix rates for both literal maximization classes, under the same additive theorem. -/
public theorem bimatrix_sharp_of_ternary (h : TernaryFriable) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
      |Real.log (binaryBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (restrictedBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

/-- Actual reduced-denominator bit lengths, with the all-size sharp error conditional
on the same additive theorem as the underlying matrix-game rate. -/
public theorem worst_denominator_bits_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-phi q n/Real.log 2|≤K*(Real.log (2*(n:ℝ)))^2 := by
  sorry

/-- The sharp law for the positive-probability spread, conditional on that theorem. -/
public theorem worst_probability_spread_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |Real.log (worstSpread q n)-phi q n|≤K*(Real.log (2*(n:ℝ)))^2 := by
  sorry

public theorem prescribed_rank_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

public theorem fair_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 := by
  sorry

public theorem bias_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log ((Delta q N)⁻¹)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

public theorem voting_sharp :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, |Real.log (W N:ℝ)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

public theorem bimatrix_sharp :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
      |Real.log (binaryBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (restrictedBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  sorry

public theorem worst_denominator_bits_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-phi q n/Real.log 2|≤K*(Real.log (2*(n:ℝ)))^2 := by
  sorry

public theorem worst_probability_spread_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |Real.log (worstSpread q n)-phi q n|≤K*(Real.log (2*(n:ℝ)))^2 := by
  sorry

end SimultaneousPatience
