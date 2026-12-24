module

public import Patience.OptimumMinimax
public import Patience.EqualizerIdentity

/-! # Extremal simultaneous patience

Each player's infimum ranges over *all* its optimal strategies. The outer
extremum is a finite maximum over integer payoff matrices, with the same
game used on both sides of the minimum. Ranks are one-based.
-/

open Matrix Set
namespace Patience
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- All row strategies occurring in an equilibrium, not a selected optimum. -/
@[expose] public def optimalRows (G : Matrix ι κ ℝ) : Set (ι → ℝ) :=
  { x | ∃ y v, SaddleAt G x y v }

/-- All equilibrium column strategies. -/
@[expose] public def optimalCols (G : Matrix ι κ ℝ) : Set (κ → ℝ) :=
  { y | ∃ x v, SaddleAt G x y v }

/-- Source quantity minimized by the row player. -/
@[expose] public def rowRankInf (G : Matrix ι κ ℝ) (k : ℕ) : ℝ :=
  sInf ((fun x => rankCost x k) '' optimalRows G)

/-- Source quantity minimized by the column player. -/
@[expose] public def colRankInf (G : Matrix ι κ ℝ) (k : ℕ) : ℝ :=
  sInf ((fun y => rankCost y k) '' optimalCols G)

/-- The smaller of the two requirements, in one fixed game. -/
@[expose] public def gameRankCost (G : Matrix ι κ ℝ) (k : ℕ) : ℝ :=
  min (rowRankInf G k) (colRankInf G k)

/-- Both players use every action in the unique equilibrium. -/
@[expose] public def UniqueFull (G : Matrix ι κ ℝ) : Prop :=
  ∃ x y v, SaddleAt G x y v ∧ (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
    ∀ x' y' v', SaddleAt G x' y' v' → x' = x ∧ y' = y ∧ v' = v

public theorem saddle_value_unique {G : Matrix ι κ ℝ} {x x' : ι → ℝ} {y y' : κ → ℝ} {v w : ℝ}
    (h : SaddleAt G x y v) (h' : SaddleAt G x' y' w) : v = w :=
  le_antisymm (guarantee_le h.1 h'.2.1 h.2.2.1 h'.2.2.2)
    (guarantee_le h'.1 h.2.1 h'.2.2.1 h.2.2.2)

public theorem optimalRows_eq_face {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x y v) : optimalRows G = {z | IsMixed z ∧ RowGuarantee G z v} := by
  ext z
  constructor
  · rintro ⟨y', w, hw⟩
    exact ⟨hw.1, saddle_value_unique hw h ▸ hw.2.2.1⟩
  · rintro ⟨hz,hr⟩
    exact ⟨y,v,hz,h.2.1,hr,h.2.2.2⟩

public theorem optimalCols_eq_face {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x y v) : optimalCols G = {z | IsMixed z ∧ ColGuarantee G z v} := by
  ext z
  constructor
  · rintro ⟨x', w, hw⟩
    exact ⟨hw.2.1, saddle_value_unique hw h ▸ hw.2.2.2⟩
  · rintro ⟨hz,hc⟩
    exact ⟨x,v,h.1,hz,h.2.2.1,hc⟩

public theorem rankCost_nonneg (p : ι → ℝ) (k : ℕ) : 0 ≤ rankCost p k := by
  cases k with
  | zero => simp [rankCost]
  | succ k =>
    by_cases hk : k < (positiveCoords p).length
    · exact inv_nonneg.mpr (rankProb_succ_pos p hk).le
    · rw [length_positiveCoords] at hk
      rw [rankCost_eq_zero_of_lt p (k := k+1) (by omega)]

/-- Upper bounds for each player's best achievable cost may be witnessed
by different strategies; each witness must be an actual optimum. -/
public theorem rowRankInf_le {G : Matrix ι κ ℝ} {x : ι → ℝ} (hx : x ∈ optimalRows G) (k : ℕ) :
    rowRankInf G k ≤ rankCost x k :=
  by
  unfold rowRankInf
  apply csInf_le (s := (fun a => rankCost a k) '' optimalRows G) _ ⟨x,hx,rfl⟩
  refine ⟨0, ?_⟩; rintro _ ⟨a,_,rfl⟩; exact rankCost_nonneg a k

public theorem colRankInf_le {G : Matrix ι κ ℝ} {y : κ → ℝ} (hy : y ∈ optimalCols G) (k : ℕ) :
    colRankInf G k ≤ rankCost y k :=
  by
  unfold colRankInf
  apply csInf_le (s := (fun a => rankCost a k) '' optimalCols G) _ ⟨y,hy,rfl⟩
  refine ⟨0, ?_⟩; rintro _ ⟨a,_,rfl⟩; exact rankCost_nonneg a k

public theorem le_gameRankCost_iff [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) (k : ℕ) (t : ℝ) :
    t ≤ gameRankCost G k ↔
      (∀ x ∈ optimalRows G, t ≤ rankCost x k) ∧ (∀ y ∈ optimalCols G, t ≤ rankCost y k) := by
  obtain ⟨a,b,v,h⟩ := exists_saddleAt G
  constructor
  · intro ht
    obtain ⟨hr,hc⟩ := le_min_iff.mp ht
    exact ⟨fun x hx => hr.trans (rowRankInf_le hx k), fun y hy => hc.trans (colRankInf_le hy k)⟩
  · rintro ⟨hr,hc⟩
    refine le_min (le_csInf ?_ (fun _ ⟨x,hx,e⟩ => e ▸ hr x hx))
      (le_csInf ?_ (fun _ ⟨y,hy,e⟩ => e ▸ hc y hy))
    · exact ⟨_,a,⟨b,v,h⟩,rfl⟩
    · exact ⟨_,b,⟨a,v,h⟩,rfl⟩

public theorem gameRankCost_unique {G : Matrix ι κ ℝ} (x : ι → ℝ) (y : κ → ℝ) (v : ℝ)
    (h : SaddleAt G x y v) (hu : ∀ a b w, SaddleAt G a b w → a = x ∧ b = y) (k : ℕ) :
    gameRankCost G k = min (rankCost x k) (rankCost y k) := by
  have hr : optimalRows G = {x} := by
    ext a; constructor
    · rintro ⟨b,w,hh⟩; exact (hu a b w hh).1
    · rintro rfl; exact ⟨y,v,h⟩
  have hc : optimalCols G = {y} := by
    ext b; constructor
    · rintro ⟨a,w,hh⟩; exact (hu a b w hh).2
    · rintro rfl; exact ⟨x,v,h⟩
  simp [gameRankCost, rowRankInf, colRankInf, hr, hc]


/-- An integer-valued payoff game with alphabet `{0,...,q}`. -/
public abbrev Grid (q m n : ℕ) := Matrix (Fin m) (Fin n) (Fin (q+1))

/-- Regard bounded integer entries as real payoffs. -/
@[expose] public def gridPayoff {q m n : ℕ} (A : Grid q m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ((A i j).val : ℝ)

public theorem gridPayoff_isPayoffGrid {q m n : ℕ} (A : Grid q m n) : IsPayoffGrid q (gridPayoff A) :=
  fun i j => ⟨(A i j).val, Nat.le_of_lt_succ (A i j).isLt, rfl⟩

public theorem exists_gridPayoff_eq {q m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPayoffGrid q G) : ∃ A : Grid q m n, gridPayoff A = G := by
  choose a ha he using h
  exact ⟨fun i j => ⟨a i j, Nat.lt_succ_of_le (ha i j)⟩, funext fun i => funext fun j => (he i j).symm⟩

/-- Unrestricted rectangular maximum at prescribed rank. -/
@[expose] public def P (q k m n : ℕ) : ℝ :=
  (Finset.univ : Finset (Grid q m n)).sup' Finset.univ_nonempty (fun A => gameRankCost (gridPayoff A) k)

/-- Games with a unique equilibrium of full support on both sides. -/
@[expose] public def fullGrid (q n : ℕ) : Finset (Grid q n n) := by
  classical exact Finset.univ.filter (fun A => UniqueFull (gridPayoff A))

/-- Maximum for a square game with unique fully mixed strategies; zero only
as a totalization when the admissible class is empty. -/
@[expose] public def U (q k n : ℕ) : ℝ := by
  classical exact if h : (fullGrid q n).Nonempty then
      (fullGrid q n).sup' h (fun A => gameRankCost (gridPayoff A) k) else 0

/-- Square rank-one patience of the full class. -/
@[expose] public def Pq (q n : ℕ) : ℝ := P q 1 n n

/-- Square rank-one patience in the unique fully mixed class. -/
@[expose] public def Uq (q n : ℕ) : ℝ := U q 1 n

@[simp] public theorem mem_fullGrid {q n : ℕ} (A : Grid q n n) :
    A ∈ fullGrid q n ↔ UniqueFull (gridPayoff A) := by classical simp [fullGrid]

public theorem P_attained (q k m n : ℕ) : ∃ A : Grid q m n, P q k m n = gameRankCost (gridPayoff A) k := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Grid q m n))) Finset.univ_nonempty
    (fun A => gameRankCost (gridPayoff A) k)
  exact ⟨i,h⟩

public theorem gameRankCost_le_P {q m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPayoffGrid q G) (k : ℕ) : gameRankCost G k ≤ P q k m n := by
  obtain ⟨A,rfl⟩ := exists_gridPayoff_eq h
  exact Finset.le_sup' (fun B => gameRankCost (gridPayoff B) k) (Finset.mem_univ A)

public theorem P_le_iff (q k m n : ℕ) (t : ℝ) :
    P q k m n ≤ t ↔ ∀ G : Matrix (Fin m) (Fin n) ℝ, IsPayoffGrid q G → gameRankCost G k ≤ t := by
  constructor
  · intro h G hG; exact (gameRankCost_le_P hG k).trans h
  · intro h
    obtain ⟨A,ha⟩ := P_attained q k m n
    exact ha ▸ h _ (gridPayoff_isPayoffGrid A)

public theorem U_attained {q n : ℕ} (h : (fullGrid q n).Nonempty) (k : ℕ) :
    ∃ A : Grid q n n, UniqueFull (gridPayoff A) ∧ U q k n = gameRankCost (gridPayoff A) k := by
  classical
  obtain ⟨A,ha,e⟩ := Finset.exists_mem_eq_sup' h (fun M => gameRankCost (gridPayoff M) k)
  exact ⟨A,(mem_fullGrid A).mp ha,by simpa [U,h] using e⟩

public theorem gameRankCost_le_U {q n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsPayoffGrid q G) (hu : UniqueFull G) (k : ℕ) : gameRankCost G k ≤ U q k n := by
  classical
  obtain ⟨A,rfl⟩ := exists_gridPayoff_eq hg
  have hm := (mem_fullGrid A).2 hu
  have hn : (fullGrid q n).Nonempty := ⟨A,hm⟩
  simp only [U, dite_eq_left hn]
  exact Finset.le_sup' (fun B => gameRankCost (gridPayoff B) k) hm

public theorem identity_uniqueFull (n : ℕ) [NeZero n] :
    UniqueFull (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let u : Fin n → ℝ := fun _ => (Fintype.card (Fin n) : ℝ)⁻¹
  have hpos : ∀ i, 0 < u i := fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨u,u,_,(saddleAt_identity_iff _ _ _).2 ⟨rfl,rfl,rfl⟩,hpos,hpos,
    fun a b w => (saddleAt_identity_iff a b w).1⟩

public theorem fullGrid_nonempty {q n : ℕ} [NeZero n] (hq : 0 < q) : (fullGrid q n).Nonempty := by
  obtain ⟨A,ha⟩ := exists_gridPayoff_eq (identity_grid (ι := Fin n) q hq)
  exact ⟨A,(mem_fullGrid A).2 (ha ▸ identity_uniqueFull n)⟩

public theorem U_le_P {q n : ℕ} [NeZero n] (hq : 0 < q) (k : ℕ) : U q k n ≤ P q k n n := by
  obtain ⟨A,_,ha⟩ := U_attained (fullGrid_nonempty (n := n) hq) k
  rw [ha]; exact gameRankCost_le_P (gridPayoff_isPayoffGrid A) k

public theorem order_le_U {q n k : ℕ} [NeZero n] (hq : 0 < q) (hk : 0 < k) (hkn : k ≤ n) :
    (n : ℝ) ≤ U q k n := by
  let u : Fin n → ℝ := fun _ => (Fintype.card (Fin n) : ℝ)⁻¹
  have ha := (saddleAt_identity_iff u u _).2 ⟨rfl,rfl,rfl⟩
  have he := gameRankCost_unique u u _ ha (fun a b w hh =>
    let h := (saddleAt_identity_iff a b w).1 hh; ⟨h.1,h.2.1⟩) k
  have hval : rankCost u k = (n : ℝ) := by
    simpa [u] using (uniform_rankCost (ι := Fin n) hk (by simpa using hkn))
  have hle := gameRankCost_le_U (identity_grid (ι := Fin n) q hq) (identity_uniqueFull n) k
  simpa [he,hval] using hle

end
end Patience
