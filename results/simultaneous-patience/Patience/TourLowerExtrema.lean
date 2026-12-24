module
public import Patience.Orders36
public import Patience.ExtremalRectangular
public import Patience.EqualizerTourExplicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Finite tour lower bound for the actual extrema
Use every coordinate of the explicit game and its unique equilibrium. In
particular, padding controls which ranks are forced simultaneously. -/
open Matrix
namespace Patience
noncomputable section

public theorem Orders.Available.real_table {j : ℕ} (h : Orders.Available (j+1)) :
    ∃ H : Matrix (Fin (j+1)) (Fin (j+1)) ℝ,
      Hᵀ*H = ((j+1:ℕ):ℝ) • 1 ∧ (∀ i,H i 0=1) ∧ (∀ i,H 0 i=1) ∧
      ∀ i k,H i k=1 ∨ H i k = -1 := by
  obtain ⟨M,hm,a,hr,hc⟩ := h
  let e := Equiv.swap (0 : Fin (j+1)) a
  let K := M.submatrix e e
  have hh : K.IsHadamard := (Matrix.isHadamard_submatrix_equiv_iff e e).2 hm
  let H := K.map (Int.castRingHom ℝ)
  refine ⟨H,?_,?_,?_,?_⟩
  · have ht : Kᵀ*K=((j+1:ℕ):ℤ) • 1 := by simpa using hh.conjTranspose_mul
    change Kᵀ.map (Int.castRingHom ℝ) * K.map (Int.castRingHom ℝ) = _
    rw [← Matrix.map_mul,ht]
    ext i l
    by_cases h : i=l <;> simp [h,Matrix.natCast_apply]
  · intro i; change ((M (e i) (e 0) : ℤ):ℝ)=1; simp [e,hc]
  · intro i; change ((M (e 0) (e i) : ℤ):ℝ)=1; simp [e,hr]
  · intro i l
    have hs := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hh.apply_mem i l)
    rcases hs with h|h <;> simp [H,h]

public theorem rankCost_eq_of_repeated_min {ι : Type*} [Fintype ι] {p : ι → ℝ} {v : ℝ}
    (hv : 0<v) (hm : ∀ i,v ≤ p i) {s k : ℕ} (hks : k < s) (E : Fin s ↪ ι) (he : ∀ i,p (E i)=v) :
    rankCost p (k+1)=v⁻¹ := by
  classical
  let t := (positiveSupport p).filter (fun i => p i ≤ v)
  have hsub : Finset.univ.map E ⊆ t := by
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨(mem_positiveSupport p _).2 (hv.trans_le (hm _)),(he j).le⟩
  have hc : k+1 ≤ t.card := hks.trans_le (by simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card hsub)
  have hk : k < (positiveSupport p).card := lt_of_lt_of_le (Nat.lt_succ_self _) (hc.trans (Finset.card_le_card (Finset.filter_subset ..)))
  have hlt : k < (positiveCoords p).length := by simpa using hk
  have hh : rankProb p (k+1) ≤ v := (rankProb_succ_le_iff_count p hk v).2 hc
  have hmin : v ≤ rankProb p (k+1) := by
    rw [rankProb_succ_of_lt p hlt]
    obtain ⟨i,_,hi⟩ := (mem_positiveCoords p).mp (List.getElem_mem (l := positiveCoords p) hlt)
    rw [← hi]; exact hm i
  simp only [rankCost,le_antisymm hh hmin]

/-- Amplification at every rank for which the single explicit game supplies
enough unit actions. The same lower bound holds in every larger rectangle. -/
public theorem tour_lower_U_P {r t q m n N : ℕ} [NeZero m] [NeZero n] [NeZero N]
    (hr : 4 ≤ r) (hav : Orders.Available r) (hq : 0 < q)
    (hfit : r^2 + r + t + 3 ≤ N) (hm : N ≤ m) (hn : N ≤ n) :
    (q*(r:ℝ)/2)^(r*(r-1)-1) ≤ U q (t+1) N ∧
    (q*(r:ℝ)/2)^(r*(r-1)-1) ≤ P q (t+1) m n := by
  cases r with
  | zero => omega
  | succ j =>
    let p := N-((j+1)^2+(j+1)+3)
    have hp : t ≤ p := by dsimp [p]; omega
    have hcard : Fintype.card (TourBorder.TourAction j p)=N := by
      rw [TourBorder.card_tourAction]; dsimp [p]; omega
    obtain ⟨H,hg,hc,hr',hs⟩ := hav.real_table
    obtain ⟨hgrid,x,y,L,hL,out⟩ := TourBorder.tour_game (by omega : 3 ≤ j) H hg hc hr' hs q p hq
    let v := ((q:ℝ)+L⁻¹)/2
    have hval : 2*v-q=L⁻¹ := by dsimp [v]; ring
    have h := (out.uniqueSaddle x y v).2 ⟨rfl,rfl,hval⟩
    have hpos := inv_pos.mpr out.positiveMass
    have hu : UniqueFull _ := ⟨x,y,v,h,fun i => hpos.trans_le (out.rowMin i), fun i => hpos.trans_le (out.colMin i),
      fun a b w hab => let he := (out.uniqueSaddle a b w).1 hab; ⟨he.1,he.2.1,by linarith [he.2.2]⟩⟩
    have he := gameRankCost_unique x y v h (fun a b w hab =>
      let hh := (out.uniqueSaddle a b w).1 hab; ⟨hh.1,hh.2.1⟩) (t+1)
    obtain ⟨E,hE⟩ := out.rowUnits
    obtain ⟨F,hF⟩ := out.colUnits
    rw [rankCost_eq_of_repeated_min hpos out.rowMin (Nat.lt_succ_of_le hp) E hE,
        rankCost_eq_of_repeated_min hpos out.colMin (Nat.lt_succ_of_le hp) F hF,inv_inv,min_self] at he
    have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have hj : 4 ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast hr
    have hb : 1 < (q:ℝ)*((j+1:ℕ):ℝ)/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hq1 (by positivity : 0 ≤ ((j+1:ℕ):ℝ))]
    have hlen : 0 < (j+1)*j-1 := Nat.sub_pos_of_lt ((by omega : 1 < j).trans_le (Nat.le_mul_of_pos_left j (Nat.succ_pos j)))
    have hlarge : 1 < L := (one_lt_pow₀ hb hlen.ne').trans_le hL
    have h0 : 0 < v := by dsimp [v]; positivity
    have htop : v < q := by dsimp [v]; linarith [inv_lt_one_of_one_lt₀ hlarge]
    simp only [Nat.add_one_sub_one]
    exact ⟨hL.trans (he ▸ gameRankCost_le_U_of_card hgrid hu hcard hcard (t+1)),
      hL.trans (he ▸ gameRankCost_le_P_rect hgrid h h0 htop (hcard.le.trans hm) (hcard.le.trans hn) (t+1))⟩

end
end Patience
