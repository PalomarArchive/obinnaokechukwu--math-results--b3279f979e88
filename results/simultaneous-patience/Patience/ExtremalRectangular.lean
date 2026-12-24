module

public import Patience.Extremal
public import Patience.EqualizerRectangular

/-! # Relabeling and rectangular lower transfers
The grid extrema use the canonical action types `Fin m` and `Fin n`.
The statements here turn a lower construction on any equivalent finite sets
into a witness for those extrema, preserving both players' rank costs.
-/

open Matrix Set
namespace Patience
noncomputable section
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

public theorem rankCost_comp_equiv (e : α ≃ ι) (x : ι → ℝ) (k : ℕ) :
    rankCost (x ∘ e) k = rankCost x k := by
  classical
  have hs : (positiveSupport (x ∘ e)).map e.toEmbedding = positiveSupport x := by
    ext i
    simp only [Finset.mem_map,mem_positiveSupport,Equiv.toEmbedding_apply,Function.comp_apply]
    constructor
    · rintro ⟨a,h,rfl⟩; exact h
    · intro h; exact ⟨e.symm i,by simpa using h,e.apply_symm_apply i⟩
  have hm := congrArg (fun s : Finset ι => s.val.map x) hs
  change (((positiveSupport (x ∘ e)).val.map e).map x) = _ at hm
  rw [Multiset.map_map] at hm
  have hp : positiveCoords (x ∘ e) = positiveCoords x := by
    unfold positiveCoords
    rw [hm]
  cases k with
  | zero => simp [rankCost]
  | succ k => simp [rankCost,rankProb,hp]

private theorem isMixed_comp_equiv (e : α ≃ ι) (p : ι → ℝ) :
    IsMixed (p ∘ e) ↔ IsMixed p := by
  simp only [IsMixed,e.sum_comp,p.comp_apply]
  exact and_congr_left fun _ => ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

public theorem saddleAt_submatrix_equiv (e : α ≃ ι) (f : β ≃ κ) (G : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) :
    SaddleAt (G.submatrix e f) (x ∘ e) (y ∘ f) v ↔ SaddleAt G x y v := by
  have hr (j : β) : ((x ∘ e) ᵥ* G.submatrix e f) j = (x ᵥ* G) (f j) :=
    e.sum_comp (fun i => x i * G i (f j))
  have hc (i : α) : (G.submatrix e f *ᵥ (y ∘ f)) i = (G *ᵥ y) (e i) :=
    f.sum_comp (fun j => G (e i) j * y j)
  simp only [SaddleAt, isMixed_comp_equiv, RowGuarantee, ColGuarantee,hr,hc,
    e.surjective.forall,f.surjective.forall]

private theorem gameRankCost_submatrix_le {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
      [Nonempty a] [Nonempty b] [Nonempty c] [Nonempty d]
      (s : a ≃ c) (t : b ≃ d) (M : Matrix c d ℝ) (k : ℕ) :
      gameRankCost (M.submatrix s t) k ≤ gameRankCost M k := by
    rw [le_gameRankCost_iff]
    constructor
    · rintro x ⟨y,v,h⟩
      have h' := (saddleAt_submatrix_equiv s t M x y v).mpr h
      exact (min_le_left _ _).trans ((rowRankInf_le ⟨_,v,h'⟩ k).trans_eq (rankCost_comp_equiv s x k))
    · rintro y ⟨x,v,h⟩
      have h' := (saddleAt_submatrix_equiv s t M x y v).mpr h
      exact (min_le_right _ _).trans ((colRankInf_le ⟨_,v,h'⟩ k).trans_eq (rankCost_comp_equiv t y k))

public theorem gameRankCost_submatrix_equiv [Nonempty ι] [Nonempty κ] [Nonempty α] [Nonempty β]
    (e : α ≃ ι) (f : β ≃ κ) (G : Matrix ι κ ℝ) (k : ℕ) :
    gameRankCost (G.submatrix e f) k = gameRankCost G k := by
  exact le_antisymm (gameRankCost_submatrix_le e f G k) (by simpa using gameRankCost_submatrix_le e.symm f.symm (G.submatrix e f) k)

/-- A lower witness on arbitrary index sets transfers to the canonical finite grid. -/
public theorem gameRankCost_le_P_of_card [Nonempty ι] [Nonempty κ] {q m n : ℕ} [NeZero m] [NeZero n]
    {G : Matrix ι κ ℝ} (hg : IsPayoffGrid q G) (hm : Fintype.card ι = m) (hn : Fintype.card κ = n)
    (k : ℕ) : gameRankCost G k ≤ P q k m n := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  let f := (Fintype.equivFinOfCardEq hn).symm
  rw [← gameRankCost_submatrix_equiv e f G k]
  exact gameRankCost_le_P (fun i j => hg (e i) (f j)) k


public theorem uniqueFull_submatrix {G : Matrix ι κ ℝ} (hu : UniqueFull G) (e : α ≃ ι) (f : β ≃ κ) :
    UniqueFull (G.submatrix e f) := by
  obtain ⟨x,y,v,h,hx,hy,hunique⟩ := hu
  refine ⟨x ∘ e,y ∘ f,v,(saddleAt_submatrix_equiv e f G x y v).2 h,fun i => hx (e i),
    fun j => hy (f j),?_⟩
  intro a b w hw
  let a' := a ∘ e.symm
  let b' := b ∘ f.symm
  have h' : SaddleAt G a' b' w := (saddleAt_submatrix_equiv e f G a' b' w).mp (by simpa [a',b',Function.comp_def] using hw)
  obtain ⟨ha,hb,hv⟩ := hunique a' b' w h'
  exact ⟨funext fun i => by simpa [a'] using congrFun ha (e i),
         funext fun j => by simpa [b'] using congrFun hb (f j),hv⟩

public theorem gameRankCost_le_U_of_card [Nonempty ι] [Nonempty κ] {q n : ℕ} [NeZero n]
    {G : Matrix ι κ ℝ} (hg : IsPayoffGrid q G) (hu : UniqueFull G) (hm : Fintype.card ι = n)
    (hn : Fintype.card κ = n) (k : ℕ) : gameRankCost G k ≤ U q k n := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  let f := (Fintype.equivFinOfCardEq hn).symm
  rw [← gameRankCost_submatrix_equiv e f G k]
  exact gameRankCost_le_U (fun i j => hg (e i) (f j)) (uniqueFull_submatrix hu e f) k

public theorem gameRankCost_le_extendRows [Nonempty ι] [Nonempty κ]
    (α : Type*) [Fintype α] {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x₀ y₀ v) (hv : 0 < v) (k : ℕ) :
    gameRankCost G k ≤ gameRankCost (extendRows α G) k := by
  apply (le_gameRankCost_iff _ _ _).2
  constructor
  · rintro x ⟨y,w,he⟩
    obtain ⟨_,hx,hg⟩ := (saddleAt_extendRows_iff h hv x y w).1 he
    calc gameRankCost G k ≤ rankCost (fun i => x (.inl i)) k := (min_le_left _ _).trans (rowRankInf_le ⟨_,v,hg⟩ k)
         _ = rankCost (padZeros α (fun i => x (.inl i))) k := (rankCost_padZeros _ k).symm
         _ = rankCost x k := congrArg (fun z => rankCost z k) hx.symm
  · rintro y ⟨x,w,he⟩
    obtain ⟨_,_,hg⟩ := (saddleAt_extendRows_iff h hv x y w).1 he
    exact (min_le_right _ _).trans (colRankInf_le ⟨_,v,hg⟩ k)

public theorem gameRankCost_le_extendCols [Nonempty ι] [Nonempty κ]
    (α : Type*) [Fintype α] {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v q : ℝ}
    (h : SaddleAt G x₀ y₀ v) (hv : v < q) (k : ℕ) :
    gameRankCost G k ≤ gameRankCost (extendCols α q G) k := by
  apply (le_gameRankCost_iff _ _ _).2
  constructor
  · rintro x ⟨y,w,he⟩
    obtain ⟨_,_,hg⟩ := (saddleAt_extendCols_iff h hv x y w).1 he
    exact (min_le_left _ _).trans (rowRankInf_le ⟨_,v,hg⟩ k)
  · rintro y ⟨x,w,he⟩
    obtain ⟨_,hy,hg⟩ := (saddleAt_extendCols_iff h hv x y w).1 he
    calc gameRankCost G k ≤ rankCost (fun j => y (.inl j)) k := (min_le_right _ _).trans (colRankInf_le ⟨_,v,hg⟩ k)
         _ = rankCost (padZeros α (fun j => y (.inl j))) k := (rankCost_padZeros _ k).symm
         _ = rankCost y k := congrArg (fun z => rankCost z k) hy.symm

/-- Every interior-value grid construction fits into every larger rectangle;
no full-support premise is imposed on the extra zero-mass actions. -/
public theorem gameRankCost_le_P_rect [Nonempty ι] [Nonempty κ] {q m n : ℕ} [NeZero m] [NeZero n]
    {G : Matrix ι κ ℝ} (hg : IsPayoffGrid q G) {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x y v) (hv₀ : 0 < v) (hvq : v < q)
    (hm : Fintype.card ι ≤ m) (hn : Fintype.card κ ≤ n) (k : ℕ) :
    gameRankCost G k ≤ P q k m n := by
  let a := Fin (m-Fintype.card ι)
  let b := Fin (n-Fintype.card κ)
  have hrow := (saddleAt_extendRows_pad (α := a) hv₀.le).2 h
  apply (gameRankCost_le_extendRows a h hv₀ k).trans
  apply (gameRankCost_le_extendCols b hrow hvq k).trans
  apply gameRankCost_le_P_of_card (extendCols_grid _ _ (extendRows_grid _ _ hg))
  · simp [a]; omega
  · simp [b]; omega


public theorem one_le_rankCost_one {p : ι → ℝ} (hm : IsMixed p) : 1 ≤ rankCost p 1 := by
  classical
  have hi : ∃ i, 0 < p i := by
    by_contra! h
    have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hm.1 i)
    simpa [hz] using hm.2
  obtain ⟨i,hi⟩ := hi
  have hk : 0 < (positiveCoords p).length := by
    rw [length_positiveCoords,Finset.card_pos]
    exact ⟨i,(mem_positiveSupport p i).2 hi⟩
  rw [rankCost,← one_div,le_div_iff₀ (rankProb_succ_pos p hk),one_mul,rankProb_succ_of_lt p hk]
  obtain ⟨a,_,ha⟩ := (mem_positiveCoords p).mp (List.getElem_mem (l := positiveCoords p) (n := 0) hk)
  rw [← ha,← hm.2]
  exact Finset.single_le_sum (fun i _ => hm.1 i) (Finset.mem_univ a)

/-- The identity lower baseline includes the endpoint min(m,n)=1, where
the value of the binary identity is on the boundary and padding need not
preserve uniqueness. -/
public theorem min_order_le_P_rect {q m n k : ℕ} [NeZero m] [NeZero n]
    (hq : 0 < q) (hk : 0 < k) (hkn : k ≤ min m n) : ((min m n : ℕ) : ℝ) ≤ P q k m n := by
  let N := min m n
  have hN : 0 < N := lt_of_lt_of_le hk hkn
  let _ : NeZero N := ⟨hN.ne'⟩
  by_cases hsmall : N = 1
  · have h1 : k = 1 := by omega
    have hG : IsPayoffGrid q (0 : Matrix (Fin m) (Fin n) ℝ) := fun _ _ => ⟨0,Nat.zero_le _,by simp⟩
    calc ((min m n : ℕ):ℝ) = 1 := by change (N:ℝ)=1; simp [hsmall]
         _ ≤ gameRankCost (0 : Matrix (Fin m) (Fin n) ℝ) k := by
           rw [h1,le_gameRankCost_iff]
           exact ⟨fun _ ⟨_,_,h⟩ => one_le_rankCost_one h.1,fun _ ⟨_,_,h⟩ => one_le_rankCost_one h.2.1⟩
         _ ≤ _ := gameRankCost_le_P hG k
  · let u : Fin N → ℝ := fun _ => (Fintype.card (Fin N) : ℝ)⁻¹
    have hpos : 0 < (Fintype.card (Fin N):ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hlt : (Fintype.card (Fin N):ℝ)⁻¹ < (q:ℝ) := by
      have hN' : (1:ℝ) < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hq' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
      simpa only [Fintype.card_fin] using (inv_lt_one_of_one_lt₀ hN').trans_le hq'
    have h := (saddleAt_identity_iff u u _).2 ⟨rfl,rfl,rfl⟩
    have hval : rankCost u k = (N:ℝ) := by simpa [u] using (uniform_rankCost (ι := Fin N) hk (by simpa [N] using hkn))
    have he := gameRankCost_unique u u _ h (fun a b w hh =>
      let hz := (saddleAt_identity_iff a b w).1 hh; ⟨hz.1,hz.2.1⟩) k
    have hle := gameRankCost_le_P_rect (m := m) (n := n) (identity_grid (ι := Fin N) q hq) h hpos hlt
      (by simpa only [Fintype.card_fin] using min_le_left m n) (by simpa only [Fintype.card_fin] using min_le_right m n) k
    simpa [he,hval,N] using hle

end
end Patience
