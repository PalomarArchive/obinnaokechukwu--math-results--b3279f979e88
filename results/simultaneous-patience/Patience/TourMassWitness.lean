module
public import Patience.TourLowerExtrema

/-! # Canonical finite games witnessing the lower bound and midpoint identity -/
open Matrix
namespace Patience
noncomputable section

/-- One game's concrete strategy, value and normalizing mass. -/
public structure MassGame (n : ℕ) where
  payoff : Matrix (Fin n) (Fin n) ℝ
  row : Fin n → ℝ
  col : Fin n → ℝ
  value : ℝ
  mass : ℝ
deriving Inhabited

/-- Both coordinate minima are realized and are equal to exactly twice the
signed displacement of the game value from the midpoint of the alphabet. -/
public structure MassGame.Valid {n : ℕ} (q : ℕ) (g : MassGame n) : Prop where
  grid : IsPayoffGrid q g.payoff
  mass_pos : 0<g.mass
  saddle : SaddleAt g.payoff g.row g.col g.value
  unique : ∀ x y v, SaddleAt g.payoff x y v → x=g.row ∧ y=g.col ∧ v=g.value
  row_min : IsLeast (Set.range g.row) g.mass⁻¹
  col_min : IsLeast (Set.range g.col) g.mass⁻¹
  midpoint : g.mass⁻¹=2*g.value-q

public theorem MassGame.Valid.uniqueFull {q n : ℕ} {g : MassGame n} (h : g.Valid q) :
    UniqueFull g.payoff := ⟨_,_,_,h.saddle,fun i => (inv_pos.2 h.mass_pos).trans_le (h.row_min.2 ⟨i,rfl⟩),
    fun j => (inv_pos.2 h.mass_pos).trans_le (h.col_min.2 ⟨j,rfl⟩),h.unique⟩

public theorem MassGame.Valid.rankCost_eq {q n : ℕ} {g : MassGame n} (h : g.Valid q) :
    gameRankCost g.payoff 1 = g.mass := by
  rw [gameRankCost_unique g.row g.col g.value h.saddle (fun a b w ha => let e := h.unique a b w ha; ⟨e.1,e.2.1⟩)]
  have aux (p : Fin n → ℝ) (hp : IsLeast (Set.range p) g.mass⁻¹) : rankCost p 1 = g.mass := by
    rw [rankCost,rankProb_one_eq_of_min p (inv_pos.2 h.mass_pos) hp.1 (fun i _ => hp.2 ⟨i,rfl⟩),inv_inv]
  simp [aux g.row h.row_min,aux g.col h.col_min]

/-- Instantiate the actual finite tour, including its own payoff matrix,
strategies and value, for every available r that fits. -/
public theorem exists_tour_mass_game {r q n : ℕ} (hr : 4≤r) (hav : Orders.Available r) (hq : 0<q)
    (hfit : r^2+r+3≤n) : ∃ g : MassGame n, g.Valid q ∧ ((q:ℝ)*r/2)^(r*(r-1)-1) ≤ g.mass := by
  classical
  cases r with
  | zero => omega
  | succ j =>
    let p := n-((j+1)^2+(j+1)+3)
    have hcard : Fintype.card (TourBorder.TourAction j p)=n := by rw [TourBorder.card_tourAction]; dsimp [p]; omega
    let e := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨H,hg,hc,hr',hs⟩ := hav.real_table
    obtain ⟨hgrid,x,y,L,hL,out⟩ := TourBorder.tour_game (by omega : 3 ≤ j) H hg hc hr' hs q p hq
    let G := TourBorder.game q (Tour.padded H hg q p) (TourBorder.leftBits j p) (TourBorder.rightBits (by omega : 2≤j) H p)
    let v := ((q:ℝ)+L⁻¹)/2
    have hv : 2*v-q = L⁻¹ := by dsimp [v]; ring
    have hh : SaddleAt G x y v := (out.uniqueSaddle x y v).2 ⟨rfl,rfl,hv⟩
    refine ⟨⟨G.submatrix e e,x∘e,y∘e,v,L⟩,?_,by simpa only [Nat.add_one_sub_one] using hL⟩
    constructor
    · exact fun i j => hgrid (e i) (e j)
    · exact out.positiveMass
    · exact (saddleAt_submatrix_equiv e e G x y v).2 hh
    · intro a b w h
      have h' : SaddleAt G (a∘e.symm) (b∘e.symm) w :=
        (saddleAt_submatrix_equiv e e G _ _ w).1 (by simpa [Function.comp_def] using h)
      obtain ⟨ha,hb,hw⟩ := (out.uniqueSaddle _ _ _).1 h'
      exact ⟨funext fun i => by simpa using congrFun ha (e i),funext fun i => by simpa using congrFun hb (e i),by linarith⟩
    · obtain ⟨E,hE⟩ := out.rowUnits
      exact ⟨⟨e.symm (E 0),by simpa using hE 0⟩,fun _ ⟨i,h⟩ => h ▸ out.rowMin (e i)⟩
    · obtain ⟨F,hF⟩ := out.colUnits
      exact ⟨⟨e.symm (F 0),by simpa using hF 0⟩,fun _ ⟨i,h⟩ => h ▸ out.colMin (e i)⟩
    · exact hv.symm

end
end Patience
