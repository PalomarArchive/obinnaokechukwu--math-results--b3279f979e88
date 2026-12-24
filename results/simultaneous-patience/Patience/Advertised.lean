module
public import Patience.SharpDenominator
public import Patience.SharpSpread
public import Patience.InverseExtrema
public import Patience.BiasLimit
public import Patience.BiasSharp
public import Patience.SharpDyadic
public import Patience.BimatrixStrategic
public import Patience.SharpExternalApplications
public import Patience.PrimitiveSource
public import Patience.EqualizerBimatrixAll
public import Patience.AdvertisedInterface
public import Patience.ButsonMajorHarperVerifiedDensityConclusions
public import Patience.MidpointLimit
public import Patience.PrescribedLocalRate
public import Patience.ProfileTheorem
public import Patience.UpperFairRoot
public import Patience.EqualizerVotingLimit

open Filter Set
open scoped ENNReal
open scoped Topology
namespace SimultaneousPatience

private theorem P_eq (q k m n : ℕ) : P q k m n = Patience.P q k m n := by cases k <;> rfl
private theorem U_eq (q k n : ℕ) : U q k n = Patience.U q k n := by cases k <;> rfl

/-- Sharp simultaneous patience limit for both classes, along every dimension. -/
public theorem simultaneous_patience_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ => (U q 1 n)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) ∧
    Tendsto (fun n : ℕ => (P q 1 n n)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 ((q:ℝ)/2)) := by
  exact Patience.simultaneous_patience_limit hq

/-- A single constant and onset apply to all ranks, rectangle shapes, and
growing integer payoff alphabets bounded by a fixed power of N. -/
public theorem prescribed_rank_local_rate (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*N/(Real.log (2*N))^A := by
  simp only [P_eq,U_eq]
  exact Patience.prescribed_rank_local_rate A hC

/-- In the actual games both least masses are attained and equal precisely
twice the signed displacement of the value from the midpoint. -/
public theorem simultaneous_patience_midpoint {q : ℕ} (hq : 0<q) :
    ∃ (G : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (x y : (n : ℕ) → Fin n → ℝ) (v e : ℕ → ℝ),
      Tendsto (fun n : ℕ => e n/(n:ℝ)) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
        GridValued q (G n) ∧ UniqueFull (G n) ∧ Saddle (G n) (x n) (y n) (v n) ∧
        IsLeast (range (x n)) (2*v n-q) ∧ IsLeast (range (y n)) (2*v n-q) ∧
        2*v n-q = (2/((q:ℝ)*Real.sqrt n))^n*Real.exp (e n) := by
  obtain ⟨g,e,he,hg⟩ := Patience.simultaneous_patience_midpoint hq
  refine ⟨fun n => (g n).payoff,fun n => (g n).row,fun n => (g n).col,fun n => (g n).value,e,he,?_⟩
  exact hg.mono fun _ h => ⟨h.1.grid,h.1.uniqueFull,h.1.saddle,h.2⟩


private def asGame {n : ℕ} (G : ReachGame n) : Patience.Fair.Game (Fin n) (Fin n) :=
  ⟨G.win,G.loss,G.win_nn,G.loss_nn,G.sum_le⟩

private def fromGame {n : ℕ} (G : Patience.Fair.Game (Fin n) (Fin n)) : ReachGame n :=
  ⟨G.win,G.loss,G.win_nn,G.loss_nn,G.sum_le⟩

private theorem sameWin {n : ℕ} (G : ReachGame n)
    (x y : Patience.Fair.Policy (Fin n) (Fin n) (Fin n)) (m : ℕ) (h : History n) :
    winBy G x.play y.play m h = Patience.Fair.winBy (asGame G) x y m h := by
  induction m generalizing h with
  | zero => rfl
  | succ k ih =>
    change (∑ i, x.play h i * ∑ j, y.play h j * (G.win i j +
      (1-(G.win i j+G.loss i j))*winBy G x.play y.play k ((i,j)::h))) =
      ∑ i, x.play h i * ∑ j, y.play h j * (G.win i j +
        (1-(G.win i j+G.loss i j))*Patience.Fair.winBy (asGame G) x y k ((i,j)::h))
    simp only [ih]

private theorem sameEventual {n : ℕ} (G : ReachGame n) (x y : Patience.Fair.Policy (Fin n) (Fin n) (Fin n)) :
    eventualWin G x.play y.play = Patience.Fair.eventualWin (asGame G) x y := by
  unfold eventualWin Patience.Fair.eventualWin
  simp only [sameWin]

private theorem sameRow {n : ℕ} (G : ReachGame n) (u : Fin n → ℝ) :
    halfRow G u ↔ ∃ hu : Patience.IsMixed u, Patience.Fair.RowHalf (asGame G) u hu := by
  constructor
  · rintro ⟨hu,hr⟩
    refine ⟨hu,fun y => ?_⟩
    rw [← sameEventual]; exact hr y.play y.mixed
  · rintro ⟨hu,hr⟩
    refine ⟨hu,fun y hy => ?_⟩
    let b : Patience.Fair.Policy (Fin n) (Fin n) (Fin n) := ⟨y,hy⟩
    exact (sameEventual G (Patience.Fair.stationary u hu) b) ▸ hr b

private theorem sameCol {n : ℕ} (G : ReachGame n) (v : Fin n → ℝ) :
    halfCol G v ↔ ∃ hv : Patience.IsMixed v, Patience.Fair.ColHalf (asGame G) v hv := by
  constructor
  · rintro ⟨hv,hc⟩
    refine ⟨hv,fun x => ?_⟩
    rw [← sameEventual]; exact hc x.play x.mixed
  · rintro ⟨hv,hc⟩
    refine ⟨hv,fun x hx => ?_⟩
    let a : Patience.Fair.Policy (Fin n) (Fin n) (Fin n) := ⟨x,hx⟩
    exact (sameEventual G a (Patience.Fair.stationary v hv)) ▸ hc a

private theorem sameGrid {n : ℕ} (q : ℕ) (G : ReachGame n) :
    fairGrid q G ↔ Patience.Fair.Admissible q (asGame G) := by
  constructor
  · rintro ⟨hg,⟨x,hx⟩,y,hy⟩
    obtain ⟨u,hr⟩ := (sameRow G x).1 hx
    obtain ⟨v,hc⟩ := (sameCol G y).1 hy
    exact ⟨hg,x,y,u,v,hr,hc⟩
  · rintro ⟨hg,x,y,hx,hy,hr,hc⟩
    exact ⟨hg,⟨x,(sameRow G x).2 ⟨hx,hr⟩⟩,y,(sameCol G y).2 ⟨hy,hc⟩⟩

private def fairEquiv (q n : ℕ) :
    {G : ReachGame n // fairGrid q G} ≃ {G : Patience.Fair.Game (Fin n) (Fin n) // Patience.Fair.Admissible q G} where
  toFun G := ⟨asGame G.val,(sameGrid q G.val).1 G.property⟩
  invFun G := ⟨fromGame G.val,(sameGrid q (fromGame G.val)).2 G.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem fairWorst_eq (q n : ℕ) (cost : (Fin n → ℝ) → ℝ≥0∞) :
    fairWorst q n cost = Patience.Fair.fairWorst q n cost := by
  let old := fun G : {G : Patience.Fair.Game (Fin n) (Fin n) // Patience.Fair.Admissible q G} =>
    min (⨅ (u : {u : Fin n → ℝ // ∃ h : Patience.IsMixed u, Patience.Fair.RowHalf G.val u h}), cost u.val)
        (⨅ (v : {v : Fin n → ℝ // ∃ h : Patience.IsMixed v, Patience.Fair.ColHalf G.val v h}), cost v.val)
  change _=⨆ G, old G
  rw [← (fairEquiv q n).iSup_comp (g := old)]
  apply iSup_congr
  intro G
  apply congrArg₂ min
  · exact (Equiv.subtypeEquivRight (sameRow G.val)).iInf_comp (g := fun u => cost u.val)
  · exact (Equiv.subtypeEquivRight (sameCol G.val)).iInf_comp (g := fun v => cost v.val)

private theorem F_eq (q n : ℕ) : F q n=Patience.Fair.F q n :=
  fairWorst_eq q n (fun p => ENNReal.ofReal (rankCost p 1))
private theorem R_eq (q n : ℕ) : R q n=Patience.Fair.R q n :=
  fairWorst_eq q n roundedness

private theorem sameWeights {ι : Type} [Fintype ι] (w : ι → ℤ) :
    votingWeights w ↔ Patience.Voting.Certified w := by
  constructor
  · rintro ⟨hm,hd,hp,hq,hw⟩; exact ⟨hm,hd,hp,hq,hw⟩
  · rintro ⟨hm,hd,hp,hq,hw⟩; exact ⟨hm,hd,hp,hq,hw⟩

private theorem W_eq (n : ℕ) : W n=Patience.Voting.W n := by
  unfold W Patience.Voting.W Patience.Voting.totals
  simp only [sameWeights]


/-- One square grid game works for every rank and both players simultaneously. -/
public theorem simultaneous_all_rank_profile {N q : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ}
    (hC : 0≤C) (hpoly : (q:ℝ)≤(N:ℝ)^C) :
    ∃ G : Matrix (Fin N) (Fin N) ℝ, GridValued q G ∧ UniqueFull G ∧
      ∀ (x y : Fin N → ℝ) (v : ℝ), Saddle G x y v → ∀ k : ℕ, 0<k → k≤N →
        |Real.log (rankCost x k)-((N-k:ℕ):ℝ)*Real.log ((q:ℝ)*Real.sqrt N/2)| ≤
          200*(C+1)*N*Real.log (Real.log (N:ℝ)) ∧
        |Real.log (rankCost y k)-((N-k:ℕ):ℝ)*Real.log ((q:ℝ)*Real.sqrt N/2)| ≤
          200*(C+1)*N*Real.log (Real.log (N:ℝ)) := by
  obtain ⟨G,hg,hu,h⟩ := Patience.simultaneous_all_rank_profile hn hq hC hpoly
  refine ⟨G,hg,hu,fun x y v hs k hk hn' => ?_⟩
  cases k <;> exact h x y v hs _ hk hn'

/-- The logarithmic fair patience and roundedness laws hold uniformly for
polynomially growing transition grids. -/
public theorem fair_logarithmic_law (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*N/(Real.log (2*N))^A := by
  simp only [F_eq,R_eq]
  exact Patience.Fair.fair_logarithmic_law A hC

/-- For fixed positive q, normalized roots of both actual fair extrema tend to √q. -/
public theorem fair_root_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun N : ℕ => (F q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) ∧
    Tendsto (fun N : ℕ => (R q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) := by
  simp only [F_eq,R_eq]
  exact Patience.Fair.fair_root_limit hq

/-- The maximum uniquely minimizing voting weight has normalized root limit one half. -/
public theorem voting_limit :
    Tendsto (fun n : ℕ => (W n:ℝ)^(1/(n:ℝ))/Real.sqrt n) atTop (𝓝 (1/2:ℝ)) := by
  simp only [W_eq]
  exact Patience.Voting.voting_limit

private theorem binaryBimatrixWorst_eq (n : ℕ) :
    binaryBimatrixWorst n = Patience.Bimatrix.allExtremum n := rfl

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
          Real.log |((B.submatrix id Fin.castSucc).det : ℝ)| := Patience.Primitive.primitive_matrix_of_sign_orth

/-- The local logarithmic rate ranges over all binary bimatrix payoff pairs. -/
public theorem all_bimatrix_logarithmic_law (a : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (binaryBimatrixWorst n)-phi 1 n|≤K*n/(Real.log (2*(n:ℝ)))^a := by
  simpa only [binaryBimatrixWorst_eq, show phi 1 = Patience.Upper.phi 1 from rfl] using
    Patience.Bimatrix.all_logarithmic_law a

private theorem phi_eq (q : ℝ) (d : ℕ) : phi q d = Patience.Upper.phi q d := rfl

private theorem restrictedBimatrixWorst_eq (n : ℕ) :
    restrictedBimatrixWorst n = Patience.Bimatrix.extremum true n := by
  have h : bimatrixFamily true n = Patience.Bimatrix.family true n := by
    ext A
    simp only [bimatrixFamily, Patience.Bimatrix.family, Patience.Bimatrix.eligible,
      Patience.Bimatrix.special, Patience.Bimatrix.UniqueNash, Finset.mem_filter]; rfl
  unfold restrictedBimatrixWorst Patience.Bimatrix.extremum
  rw [h]
  rfl

/-- Both literal inverse-grid maxima have the same uniform logarithmic rate. -/
public theorem inverse_grid_local_rate (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(m:ℝ)^C →
      ∀ unitOnly : Bool, |Real.log (inverseGridMax unitOnly q m)-phi q m| ≤
        K*m/(Real.log (2*m))^A := by
  exact Patience.inverseGridMax_local_rate A hC

/-- The unconditional normalized root limit of the least nonzero bias. -/
public theorem least_bias_root_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*(Delta q n)^(1/(n:ℝ))) atTop (𝓝 (2/(q:ℝ))) := by
  exact Patience.Bias.Delta_root_limit hq

/-- The square rank-one error is log-squared on the exact dyadic sequence. -/
public theorem dyadic_sharp_rank_one {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℕ in atTop,
      let N := dyadicSize ⌈C⌉₊ a
      ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
        |Real.log (P q 1 N N)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
        |Real.log (U q 1 N)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  exact Patience.Sharp.dyadic_sharp_rank_one hC

private theorem extendedRow_eq {ι : Type} (G : Matrix ι ι ℝ) :
    extendedRow G = Patience.Bimatrix.rowPay G := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem extendedCol_eq {ι : Type} (G : Matrix ι ι ℝ) :
    extendedCol G = Patience.Bimatrix.colPay G := by
  ext i j
  rcases i with i|(_|_) <;> rcases j with j|(_|_) <;> rfl

/-- Positive playerwise scaling and opponent-only shifts cannot make this extension constant-sum. -/
public theorem extension_not_constant_sum_equivalent {ι : Type} [Fintype ι] [Nontrivial ι]
    (G : Matrix ι ι ℝ) (hG : UniqueFull G) :
    ¬ ∃ (a b : ℝ) (passiveRow passiveCol : ι ⊕ Bool → ℝ) (c : ℝ), 0<a ∧ 0<b ∧
      ∀ i j, a*extendedRow G i j + passiveRow j + (b*extendedCol G i j + passiveCol i) = c := by
  simpa only [extendedRow_eq, extendedCol_eq] using
    Patience.Bimatrix.extension_not_constant_sum_equivalent G hG

/-- The all-size sharp prescribed-rank rate, conditional on the external additive theorem. -/
public theorem prescribed_rank_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  simpa only [P_eq, U_eq, phi_eq] using Patience.Sharp.prescribed_rank_sharp_of_ternary h hC

/-- Sharp fair patience and roundedness, conditional on the same external additive theorem. -/
public theorem fair_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 := by
  simpa only [F_eq, R_eq, Patience.Fair.fairMain] using Patience.Sharp.fair_sharp_of_ternary h hC

/-- This is the conditional version of the sharp least-bias law. See `bias_sharp` for the unconditional sharp logarithmic law. -/
public theorem bias_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log ((Delta q N)⁻¹)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  exact Patience.Bias.Delta_sharp_of_ternary h hC

/-- Sharp uniquely minimizing voting weight, conditional on the external additive theorem. -/
public theorem voting_sharp_of_ternary (h : TernaryFriable) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, |Real.log (W N:ℝ)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  simpa only [W_eq, phi_eq] using Patience.Sharp.voting_sharp_of_ternary h

/-- Sharp bimatrix rates for both literal maximization classes, under the same additive theorem. -/
public theorem bimatrix_sharp_of_ternary (h : TernaryFriable) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
      |Real.log (binaryBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (restrictedBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  obtain ⟨K, hK, ha⟩ := (Patience.Sharp.bimatrix_sharp_of_ternary h).2
  refine ⟨K, hK, ?_⟩
  filter_upwards [ha, eventually_gt_atTop (0:ℕ)] with n hn hn'
  constructor
  · simpa only [binaryBimatrixWorst_eq, phi_eq, Patience.Bimatrix.extremum_false_eq_all hn'] using hn false
  · simpa only [restrictedBimatrixWorst_eq, phi_eq] using hn true

private theorem worstDenominatorBits_eq (q n : ℕ) :
    worstDenominatorBits q n = Patience.Sharp.worstDenominatorBits q n := rfl

private theorem worstSpread_eq (q n : ℕ) :
    worstSpread q n = Patience.Sharp.worstSpread q n := rfl

/-- Actual reduced-denominator bit lengths, with the all-size sharp error conditional
on the same additive theorem as the underlying matrix-game rate. -/
public theorem worst_denominator_bits_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-phi q n/Real.log 2|≤K*(Real.log (2*(n:ℝ)))^2 := by
  simpa only [worstDenominatorBits_eq, phi_eq] using Patience.Sharp.worstDenominatorBits_sharp_of_ternary h hC

/-- The sharp law for the positive-probability spread, conditional on that theorem. -/
public theorem worst_probability_spread_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |Real.log (worstSpread q n)-phi q n|≤K*(Real.log (2*(n:ℝ)))^2 := by
  simpa only [worstSpread_eq, phi_eq] using Patience.Sharp.worstSpread_sharp_of_ternary h hC

public theorem prescribed_rank_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (U q k N)-phi q (N-k)| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  exact prescribed_rank_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified hC

public theorem fair_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 ∧
      |Real.log (R q N).toReal-(N:ℝ)/2*Real.log ((q:ℝ)*Real.sqrt N)| ≤ K*Real.sqrt (N:ℝ)*(Real.log (2*N))^2 := by
  exact fair_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified hC

public theorem bias_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log ((Delta q N)⁻¹)-phi q N| ≤ K*(Real.log (2*(N:ℝ)))^2 := by
  exact bias_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified hC

public theorem voting_sharp :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, |Real.log (W N:ℝ)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  exact voting_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified

public theorem bimatrix_sharp :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
      |Real.log (binaryBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 ∧
      |Real.log (restrictedBimatrixWorst N)-phi 1 N|≤K*(Real.log (2*(N:ℝ)))^2 := by
  exact bimatrix_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified

public theorem worst_denominator_bits_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-phi q n/Real.log 2|≤K*(Real.log (2*(n:ℝ)))^2 := by
  exact worst_denominator_bits_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified hC

public theorem worst_probability_spread_sharp {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |Real.log (worstSpread q n)-phi q n|≤K*(Real.log (2*(n:ℝ)))^2 := by
  exact worst_probability_spread_sharp_of_ternary Patience.Sharp.smoothHarper_ternaryFriable_verified hC

end SimultaneousPatience
