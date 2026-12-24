module
public import Patience.SharpExternal
public import Patience.EqualizerApplicationLog
public import Mathlib.Data.Rat.Lemmas

/-! # Worst forced bit length of an individual reduced denominator (§6.1)

Strategies here are rational vectors with optimality checked over the real
game. Denominators are those of individual reduced rationals, not the
integer clearing the whole vector. The latter supplies only an upper bound. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real Finset Matrix
open scoped Topology
noncomputable section

def denominatorBits {n : ℕ} (p : Fin n → ℚ) : ℕ :=
  Finset.univ.sup (fun i => Nat.log 2 (p i).den + 1)

def optimalRatRows {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :=
  {p : Fin n → ℚ | (fun i => (p i : ℝ)) ∈ optimalRows G}

def optimalRatCols {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :=
  {p : Fin n → ℚ | (fun i => (p i : ℝ)) ∈ optimalCols G}

def gameDenominatorBits {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  min (sInf ((fun p => (denominatorBits p : ℝ)) '' optimalRatRows G))
      (sInf ((fun p => (denominatorBits p : ℝ)) '' optimalRatCols G))

def worstDenominatorBits (q n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun A : Grid q n n => gameDenominatorBits (gridPayoff A))

private theorem log_den_le_bits (d : ℕ) (hd : 0 < d) :
    log (d:ℝ)/log 2 ≤ ((Nat.log 2 d+1:ℕ):ℝ) := by
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  apply (div_le_iff₀ h2).2
  have hp := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  have ht := log_le_log (show (0:ℝ)<d by exact_mod_cast hd)
    (show (d:ℝ)≤(2:ℝ)^(Nat.log 2 d+1) by exact_mod_cast hp.le)
  rwa [Real.log_pow] at ht

private theorem bits_le_log_den (d : ℕ) (hd : 0 < d) :
    ((Nat.log 2 d+1:ℕ):ℝ) ≤ log (d:ℝ)/log 2+1 := by
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hp := Nat.pow_log_le_self 2 hd.ne'
  have ht := log_le_log (show (0:ℝ)<(2:ℝ)^Nat.log 2 d by positivity)
    (show (2:ℝ)^Nat.log 2 d≤d by exact_mod_cast hp)
  rw [Real.log_pow] at ht
  push_cast
  exact add_le_add_left ((le_div_iff₀ h2).2 ht) 1

/-- A positive probability of size a/b forces the reduced denominator to
be at least its reciprocal. This uses integrality of the actual numerator. -/
theorem inverse_le_reduced_denominator (p : ℚ) (hp : 0 < (p:ℝ)) :
    ((p:ℝ)⁻¹) ≤ (p.den:ℝ) := by
  have hd : (0:ℝ) < p.den := by exact_mod_cast p.den_pos
  have he : (p:ℝ) = ((p.num:ℤ):ℝ)/(p.den:ℝ) := by rw [Rat.cast_def]
  have hn : (0:ℝ) < (p.num:ℝ) := by
    have := (lt_div_iff₀ hd).1 (he ▸ hp)
    simpa using this
  have hn' : 1 ≤ (p.num:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ p.num by exact_mod_cast hn)
  rw [← one_div]
  apply (div_le_iff₀ hp).2
  rw [he,mul_div_cancel₀ _ hd.ne']
  exact hn'

private theorem denominatorBits_lower {n : ℕ} (p : Fin n → ℚ) (h : IsMixed (fun i => (p i : ℝ))) :
    log (rankCost (fun i => (p i : ℝ)) 1)/log 2 ≤ (denominatorBits p:ℝ) := by
  let x := fun i => (p i : ℝ)
  have hpos : ∃ i, 0<x i := by
    by_contra! hnp
    have hz (i : Fin n) : x i = 0 := le_antisymm (hnp i) (h.1 i)
    have ha := h.2
    change (∑ i,x i) = 1 at ha
    simp [hz] at ha
  obtain ⟨i,hi⟩ := hpos
  have hlen : 0 < (positiveCoords x).length := by
    rw [length_positiveCoords]
    exact Finset.card_pos.mpr ⟨i,(mem_positiveSupport x i).2 hi⟩
  obtain ⟨j,hj,he⟩ := (mem_positiveCoords x).1 (List.getElem_mem (l:=positiveCoords x) hlen)
  change log (rankCost x 1)/log 2 ≤ _
  rw [rankCost,rankProb_succ_of_lt x hlen,← he]
  have hp : 0 < (p j : ℝ) := hj
  have hi := inverse_le_reduced_denominator (p j) hp
  have hl := log_le_log (inv_pos.mpr hp) hi
  exact (div_le_div_of_nonneg_right hl (log_nonneg (by norm_num))).trans
    ((log_den_le_bits _ (p j).den_pos).trans (by
      exact_mod_cast (Finset.le_sup (f := fun i : Fin n => Nat.log 2 (p i).den+1)
        (Finset.mem_univ j))))

/-- A genuine rational strategy realizing a cleared vector, with every
reduced coordinate denominator at most the positive clearing integer. -/
theorem ratStrategy_of_cleared {n : ℕ} {p : Fin n → ℝ} {d : ℤ} (hd : 0<d)
    (hc : ∀ i, ∃ z : ℤ, (d:ℝ)*p i = z) :
    ∃ a : Fin n → ℚ, (∀ i, (a i : ℝ)=p i) ∧ ∀ i, ((a i).den:ℤ)≤d := by
  choose z hz using hc
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨fun i => Rat.divInt (z i) d,?_,?_⟩
  · intro i
    rw [Rat.cast_divInt_of_ne_zero _ hd'.ne',← hz i]
    field_simp
  · intro i
    exact Int.le_of_dvd hd (Rat.den_dvd (z i) d)

private theorem denominatorBits_upper {n : ℕ} [NeZero n] (p : Fin n → ℚ) {D : ℝ}
    (h : ∀ i, ((p i).den:ℝ)≤D) :
    (denominatorBits p:ℝ) ≤ log D/log 2+1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) (fun i => Nat.log 2 (p i).den+1) hne
  have hs : denominatorBits p = Nat.log 2 (p j).den+1 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i hi => hm i hi)
    · exact Finset.le_sup (f:=fun i : Fin n => Nat.log 2 (p i).den+1) hj
  rw [hs]
  exact (bits_le_log_den _ (p j).den_pos).trans
    (add_le_add_left (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast (p j).den_pos) (h j)) (log_nonneg (show (1:ℝ)≤2 by norm_num))) 1)

/-- Each grid admits one pair of rational optimal strategies with all
individual denominator bit lengths controlled by the same source height. -/
theorem rational_saddle_denominator_bounds {q n : ℕ} [NeZero n] (G : Grid q n n) :
    ∃ x ∈ optimalRatRows (gridPayoff G), ∃ y ∈ optimalRatCols (gridPayoff G),
      (denominatorBits x:ℝ) ≤ log (Upper.heightBound q n)/log 2+1 ∧
      (denominatorBits y:ℝ) ≤ log (Upper.heightBound q n)/log 2+1 := by
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => (G i j).val
  have he : B.map (fun z : ℤ => (z : ℝ)) = gridPayoff G := by
    ext i j
    change (((G i j).val : ℤ) : ℝ) = ((G i j).val : ℝ)
    exact Int.cast_natCast _
  have hg (i j : Fin n) : (B i j : ℝ) ∈ Set.Icc 0 (q:ℝ) := by
    exact ⟨by dsimp [B]; positivity,by dsimp [B]; exact_mod_cast (Nat.le_of_lt_succ (G i j).isLt)⟩
  obtain ⟨p,r,v,hpr,Hx,Hy⟩ := Upper.exists_vertex_saddle B (q:ℤ) (by positivity) (by simpa using hg)
  rw [he] at hpr
  obtain ⟨dx,hdx,hxd,_,hcx⟩ := Hx.2.1
  obtain ⟨dy,hdy,hyd,_,hcy⟩ := Hy.2.1
  obtain ⟨x,hx,hxd'⟩ := ratStrategy_of_cleared hdx hcx
  obtain ⟨y,hy,hyd'⟩ := ratStrategy_of_cleared hdy hcy
  simp only [Fintype.card_fin,min_self,Int.cast_natCast] at hxd hyd
  refine ⟨x,?_,y,?_,denominatorBits_upper x (fun i => ?_),
    denominatorBits_upper y (fun i => ?_)⟩
  · exact ⟨r,v,(funext hx).symm ▸ hpr⟩
  · exact ⟨p,v,(funext hy).symm ▸ hpr⟩
  · exact (by exact_mod_cast hxd' i : ((x i).den:ℝ)≤dx).trans hxd
  · exact (by exact_mod_cast hyd' i : ((y i).den:ℝ)≤dy).trans hyd

theorem worstDenominatorBits_compare {q n : ℕ} [NeZero n] (hq : 0<q) :
    log (P q 1 n n)/log 2 ≤ worstDenominatorBits q n ∧
      worstDenominatorBits q n ≤ log (Upper.heightBound q n)/log 2+1 := by
  have hβ (S : Set (Fin n → ℚ)) : BddBelow ((fun p => (denominatorBits p:ℝ)) '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,_,rfl⟩
    positivity
  constructor
  · obtain ⟨A,hA⟩ := P_attained q 1 n n
    let G := gridPayoff A
    obtain ⟨x,hx,y,hy,_,_⟩ := rational_saddle_denominator_bounds A
    have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
    have hP : 0<P q 1 n n := hn.trans_le (by
      simpa using (min_order_le_P_rect (m:=n) (n:=n) (k:=1) hq (by decide) (by simpa using (show 1≤n from NeZero.pos n))))
    have hG := (le_gameRankCost_iff G 1 (P q 1 n n)).mp hA.le
    have h2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
    have hb : log (P q 1 n n)/log 2 ≤ gameDenominatorBits G := by
      apply le_min
      · apply le_csInf (Set.Nonempty.image _ ⟨x,hx⟩)
        rintro _ ⟨p,hp,rfl⟩
        have hb := div_le_div_of_nonneg_right (log_le_log hP (hG.1 _ hp)) h2
        obtain ⟨_,_,hh⟩ := hp
        exact hb.trans (denominatorBits_lower p hh.1)
      · apply le_csInf (Set.Nonempty.image _ ⟨y,hy⟩)
        rintro _ ⟨p,hp,rfl⟩
        have hb := div_le_div_of_nonneg_right (log_le_log hP (hG.2 _ hp)) h2
        obtain ⟨_,_,hh⟩ := hp
        exact hb.trans (denominatorBits_lower p hh.2.1)
    exact hb.trans (Finset.le_sup' (fun B : Grid q n n => gameDenominatorBits (gridPayoff B))
      (Finset.mem_univ A))
  · apply Finset.sup'_le
    intro A _
    obtain ⟨x,hx,y,hy,hxb,hyb⟩ := rational_saddle_denominator_bounds A
    exact ((min_le_left _ _).trans (csInf_le (hβ _) ⟨x,hx,rfl⟩)).trans hxb

private theorem height_log_bound {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    log (Upper.heightBound q n) ≤ Upper.phi q n + log n/2+2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hscale : 1+(n:ℝ)*(q:ℝ)^2/4 ≤ (q:ℝ)^2*(1+(n:ℝ)*1^2/4) := by
    nlinarith only [one_le_pow₀ hq1 (n:=2)]
  have hheight : Upper.heightBound q n ≤ (q:ℝ)^n * Upper.heightBound 1 n := by
    unfold Upper.heightBound
    calc
      _ ≤ √(n:ℝ) * (√((q:ℝ)^2*(1+(n:ℝ)*1^2/4)))^n := by
        gcongr
      _ = _ := by
        rw [sqrt_mul (by positivity),sqrt_sq hq'.le,mul_pow]
        ring
  have hup := log_le_log (by unfold Upper.heightBound; positivity) hheight
  have hb : 0 < Upper.heightBound 1 n := by unfold Upper.heightBound; positivity
  rw [log_mul (by positivity) hb.ne',log_pow] at hup
  have hphi : Upper.phi q n = (n:ℝ)*log q + Upper.phi 1 n := by
    unfold Upper.phi
    rw [one_mul,show (q:ℝ)*√(n:ℝ)/2=(q:ℝ)*(√(n:ℝ)/2) by ring,
      log_mul hq'.ne' (by positivity)]
    ring
  linarith only [hup,hphi,binary_height_log hn]

/-- The worst forced number of bits has the source base-two main term
`N*log₂(q*sqrt N/2)` and a uniform squared-logarithmic error. As in the
source rank-one theorem the all-orders estimate has an external input. -/
theorem worstDenominatorBits_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-Upper.phi q n/log 2|≤K*(log (2*(n:ℝ)))^2 := by
  obtain ⟨K,hK,he⟩ := prescribed_rank_sharp_of_ternary h hC
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨(K+C+5)/log 2,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (2^128:ℕ)] with n hs hn q hq hpoly
  let L := log (2*(n:ℝ))
  have hn2 : 2≤n := (by decide : 2≤2^128).trans hn
  have hn0 : 0<n := by omega
  let _ : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨hlo,hup⟩ := worstDenominatorBits_compare (n:=n) hq
  obtain ⟨hl,_⟩ := abs_le.mp ((hs q 1 n n (min_self n) hq hpoly (by decide) (by omega)).1)
  have hh := phi_increment hn2 hC.le (show 0<n-1 by omega) (Nat.sub_le n 1) le_rfl hq hpoly
  change Upper.phi q n-Upper.phi q (n-1) ≤ ((n-(n-1):ℕ):ℝ)*((C+1)*L+1) at hh
  rw [show n-(n-1)=1 by omega,Nat.cast_one,one_mul] at hh
  have hH := height_log_bound hq hn0
  obtain ⟨hL,_,_,_,_,_⟩ := log_controls (h:=n) hn hq hn0 le_rfl hC.le hpoly
  change 1≤L at hL
  have hL2 : L≤L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0≤L by linarith)]
  have hlog2 : log (2:ℝ)≤1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogn : log (n:ℝ) ≤ L := by
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    exact log_le_log hnR (by linarith)
  let W := worstDenominatorBits q n
  have hlo' : log (P q 1 n n) ≤ W*log 2 := (div_le_iff₀ h2).1 hlo
  have hup' : W*log 2 ≤ log (Upper.heightBound q n) + log 2 := by
    calc W*log 2 ≤ (log (Upper.heightBound q n)/log 2+1)*log 2 :=
           mul_le_mul_of_nonneg_right hup h2.le
         _ = _ := by field_simp
  have hleft : -(K+C+5)*L^2 ≤ W*log 2 - Upper.phi q n := by
    change -(K*L^2) ≤ _ at hl
    nlinarith [mul_le_mul_of_nonneg_left hL2 hC.le]
  have hright : W*log 2 - Upper.phi q n ≤ (K+C+5)*L^2 := by
    have hx : 5≤K+C+5 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg L)]
  change |W-Upper.phi q n/log 2| ≤ ((K+C+5)/log 2)*L^2
  rw [abs_le]
  have heq : W-Upper.phi q n/log 2 = (W*log 2-Upper.phi q n)/log 2 := by
    field_simp
  rw [heq]
  constructor
  · rw [show -((K+C+5)/log 2*L^2) = (-(K+C+5)*L^2)/log 2 by ring]
    exact div_le_div_of_nonneg_right hleft h2.le
  · rw [show (K+C+5)/log 2*L^2 = ((K+C+5)*L^2)/log 2 by ring]
    exact div_le_div_of_nonneg_right hright h2.le

end
end Patience.Sharp
