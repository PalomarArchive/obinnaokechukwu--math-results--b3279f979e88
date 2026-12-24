module
public import Patience.EqualizerBimatrixDenominator
/-! # A bounded equilibrium chosen from any given bimatrix equilibrium -/
open Matrix Set Patience.Upper
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem mixed_pos {α : Type*} [Fintype α] (p : α → ℝ) (h : IsMixed p) :
    ∃ i,0<p i := by
  by_contra! hh
  have hz (i : α) := le_antisymm (hh i) (h.1 i)
  simpa [hz] using h.2

@[expose] public def Clears {α : Type*} (p : α → ℝ) (D : ℝ) : Prop :=
  ∃ d : ℤ,0<d ∧ (d:ℝ)≤D ∧ ∀ i,∃ a : ℤ,(d:ℝ)*p i=a

/-- Replace one player's distribution without losing any old opposing best
reply; the common denominator pays only for the original binary alphabet. -/
public theorem replace_face (P : Matrix ι κ ℝ) (hp : IsPayoffGrid 1 P) (x : ι → ℝ) (y : κ → ℝ)
    (v : ℝ) (hx : IsMixed x) (hy : IsMixed y) (hbest : best y (x ᵥ* P) v) :
    ∃ z u, IsMixed z ∧ (∀ i,x i=0 → z i=0) ∧ best y (z ᵥ* P) u ∧
      Clears z (heightBound 1 (min (Fintype.card ι) (Fintype.card κ))) := by
  classical
  choose t ht he using hp
  let G : Matrix ι κ ℤ := of fun i j => ((t i j):ℤ)
  have cast : G.map (fun z : ℤ => (z:ℝ))=P := by
    ext i j; simpa [G] using (he i j).symm
  obtain ⟨j,hj⟩ := mixed_pos y hy
  have h0 : Face P x y j x := ⟨hx,fun _ => id,fun k => (hbest.1 k).trans_eq (hbest.2 j hj).symm,
    fun k hk => (hbest.2 k hk).trans (hbest.2 j hj).symm⟩
  obtain ⟨z,hz,hm⟩ := extreme_face P x y j h0
  have hgrid (i : ι) (k : κ) : (G i k:ℝ)∈Icc 0 1 := by
    change (((t i k:ℕ):ℤ):ℝ)∈Icc 0 1
    exact ⟨by positivity,by exact_mod_cast ht i k⟩
  obtain ⟨d,hd,hle,_,hc⟩ := face_denominator G 1 hgrid x y j z (cast ▸ hz) (cast ▸ hm)
  exact ⟨z,_,hz.1,hz.2.1,⟨hz.2.2.1,hz.2.2.2⟩,d,hd,hle,hc⟩

public theorem rankCost_le_clears {α : Type*} [Fintype α] {p : α → ℝ} {D : ℝ}
    (hd : Clears p D) (k : ℕ) : rankCost p k ≤ D := by
  obtain ⟨d,hd,hle,hc⟩ := hd
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  cases k with
  | zero => simpa [rankCost] using hdp.le.trans hle
  | succ k =>
    by_cases hh : k<(positiveCoords p).length
    · obtain ⟨i,hi,he⟩ := (mem_positiveCoords p).mp (List.getElem_mem (l:=positiveCoords p) hh)
      rw [rankCost,rankProb_succ_of_lt p hh,←he]
      obtain ⟨a,ha⟩ := hc i
      have hp : 0<(a:ℝ) := ha ▸ mul_pos hdp hi
      have hp' : 0<a := by exact_mod_cast hp
      apply le_trans _ hle
      apply (inv_le_iff_one_le_mul₀ hi).mpr
      rw [ha]; exact_mod_cast (show 1≤a by omega)
    · have hcard : (positiveSupport p).card < k+1 := by rw [←length_positiveCoords]; omega
      rw [rankCost_eq_zero_of_lt p hcard]; exact hdp.le.trans hle

/-- From ANY specified Nash equilibrium, find another Nash equilibrium with
each mixed strategy on its former support and each common denominator
bounded by H₁(min(m,n)). The two payoff arrays can be unrelated. -/
public theorem bounded_nash (A B : Matrix ι κ ℝ) (ha : IsPayoffGrid 1 A) (hb : IsPayoffGrid 1 B)
    (x : ι → ℝ) (y : κ → ℝ) (hs : Nash A B x y) :
    ∃ z w, Nash A B z w ∧ (∀ i,x i=0 → z i=0) ∧ (∀ j,y j=0 → w j=0) ∧
      Clears z (heightBound 1 (min (Fintype.card ι) (Fintype.card κ))) ∧
      Clears w (heightBound 1 (min (Fintype.card ι) (Fintype.card κ))) := by
  obtain ⟨hx,hy,r,c,hr,hc⟩ := hs
  obtain ⟨z,u,hz,zs,bz,zd⟩ := replace_face B hb x y c hx hy hc
  have ha' : IsPayoffGrid 1 Aᵀ := fun j i => ha i j
  have hrt : best x (y ᵥ* Aᵀ) r := by rwa [vecMul_transpose]
  obtain ⟨w,v,hw,ws,bw,wd⟩ := replace_face Aᵀ ha' y x r hy hx hrt
  rw [vecMul_transpose] at bw
  rw [min_comm] at wd
  refine ⟨z,w,⟨hz,hw,v,u,⟨bw.1,fun i hi => bw.2 i ?_⟩,⟨bz.1,fun j hj => bz.2 j ?_⟩⟩,zs,ws,zd,wd⟩
  · exact lt_of_le_of_ne (hx.1 i) (fun hh => hi.ne' (zs i hh.symm))
  · exact lt_of_le_of_ne (hy.1 j) (fun hh => hj.ne' (ws j hh.symm))
end Patience.Bimatrix
