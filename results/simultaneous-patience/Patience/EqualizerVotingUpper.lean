module
public import Patience.EqualizerVotingPair
public import Patience.UpperBound

/-! # A binary incidence game bounds every minimum-sum self-dual rule

The voter distributes unit mass on the coordinates; the opposing player
chooses a winning ballot. Self-duality gives a strict margin above half.
An extreme optimal distribution retains this margin, and its common
denominator yields an integer majority representation of the original rule.
-/
open Matrix
open scoped BigOperators Matrix
namespace Patience.Voting
variable {ι : Type*} [Fintype ι]
/-- A self-dual rule represented by a quota is already represented by
strict majority of the same weights, and no signed ballot is a tie. -/
public theorem strict_majority {R : (ι → Bool) → Prop} {w : ι → ℤ} {q : ℝ}
    (h : quotaRep R w q) (hd : ∀ u, R u ↔ ¬R (fun i => !(u i))) :
    ∀ u, (R u → (∑ i,w i) < 2*yesWeight w u) ∧
      (¬R u → 2*yesWeight w u < ∑ i,w i) := by
  have pos (u : ι → Bool) (hu : R u) : (∑ i,w i) < 2*yesWeight w u := by
    have hw := (h.2 u).mp hu
    have hl := lt_of_not_ge fun hl => (hd u).mp hu ((h.2 _).mpr hl)
    rw [complement_yes] at hl
    have hh : (∑ i,w i) - yesWeight w u < yesWeight w u := by exact_mod_cast hl.trans_le hw
    omega
  intro u; refine ⟨pos u,?_⟩
  intro hu; have hc := pos _ (not_not.mp (fun hh => hu ((hd u).mpr hh)))
  rw [complement_yes] at hc; omega

/-- Actual integral majority representation of every self-dual weighted rule,
with the binary-grid common denominator as total, independent of former quota. -/
public theorem bounded_majority [Nonempty ι] {R : (ι → Bool) → Prop} {w : ι → ℤ} {q : ℝ}
    (h : quotaRep R w q) (hd : ∀ u, R u ↔ ¬R (fun i => !(u i))) :
    ∃ z : ι → ℤ, quotaRep R z ((((∑ i,z i):ℤ):ℝ)/2) ∧
      ((∑ i,z i : ℤ):ℝ) ≤ Upper.heightBound 1 (Fintype.card ι) := by
  classical
  let J := {u : ι → Bool // R u}
  have : Nonempty J := by
    let u : ι → Bool := fun _ => false
    by_cases hu : R u
    · exact ⟨⟨u,hu⟩⟩
    · exact ⟨⟨_,not_not.mp (fun hh => hu ((hd u).mpr hh))⟩⟩
  let : Fintype J := Fintype.ofFinite J
  let M : Matrix ι J ℤ := Matrix.of fun i j => if j.val i then 1 else 0
  let P := M.map (fun t : ℤ => (t:ℝ))
  have hG (i : ι) (j : J) : (M i j:ℝ) ∈ Set.Icc 0 1 := by
    cases he : j.val i <;> norm_num [M,he]
  obtain ⟨x,v,hx,hg,hmax,hext⟩ := exists_extreme_row_optimum P
  obtain ⟨_,d,hd',hbound,_,hcoords⟩ := Upper.extreme_row_denominator M 1 hG x v hx hg hmax hext
  have inc (a : ι → ℤ) (j : J) : ((fun i => (a i:ℝ)) ᵥ* P) j = (yesWeight a j.val : ℝ) := by
    simp only [vecMul,dotProduct,P,M,map_apply,of_apply,yesWeight,Int.cast_sum]
    apply Finset.sum_congr rfl; intro i _
    cases j.val i <;> simp
  let s : ℝ := ∑ i, (w i:ℝ)
  have hs : 0<s := by
    by_contra! hn
    have h0 : ∀ i,w i=0 := by
      intro i
      have hi : (w i:ℝ) ≤ s := Finset.single_le_sum (f := fun j => (w j : ℝ)) (fun j _ => by exact_mod_cast h.1 j) (Finset.mem_univ i)
      exact le_antisymm (by exact_mod_cast hi.trans hn) (h.1 i)
    obtain ⟨j⟩ := ‹Nonempty J›
    have hbad := (strict_majority h hd j.val).1 j.property
    simp [h0,yesWeight] at hbad
  let y := s⁻¹ • fun i => (w i : ℝ)
  have hy : IsMixed y := ⟨fun i => mul_nonneg (inv_pos.mpr hs).le (by change 0 ≤ (w i:ℝ); exact_mod_cast h.1 i),
    by change (∑ i,s⁻¹*(w i:ℝ))=1; rw [← Finset.mul_sum,show (∑ i,(w i:ℝ))=s from rfl,inv_mul_cancel₀ hs.ne']⟩
  have margin : 1/2 < rowSecurity P y := by
    apply (Finset.lt_inf'_iff _).mpr
    intro j _
    rw [show y ᵥ* P=s⁻¹ • ((fun i => (w i:ℝ)) ᵥ* P) from smul_vecMul ..]
    change 1/2<s⁻¹*_
    rw [inc,inv_mul_eq_div,lt_div_iff₀ hs]
    have ht := (strict_majority h hd j.val).1 j.property
    have ht' : s < 2*(yesWeight w j.val:ℝ) := by dsimp [s]; exact_mod_cast ht
    linarith
  have hv := margin.trans_le (hmax y _ hy ((le_rowSecurity_iff P y _).mp le_rfl))
  choose z hz using hcoords
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd'
  have hz0 : ∀ i, 0≤z i := fun i => by
    have he := mul_nonneg hdpos.le (hx.1 i); rw [hz i] at he; exact_mod_cast he
  have hsum : (∑ i,z i)=d := by
    have he : (∑ i,(z i:ℝ))=(d:ℝ) := by simp_rw [←hz]; rw [←Finset.mul_sum,hx.2,mul_one]
    exact_mod_cast he
  have better (u : ι → Bool) (hu : R u) : (d:ℝ)/2 < (yesWeight z u:ℝ) := by
    let j : J := ⟨u,hu⟩
    have he : (fun i => (z i:ℝ))= (d:ℝ) • x := funext fun i => (hz i).symm
    have hf := inc z j
    rw [he,smul_vecMul] at hf
    change (d:ℝ)*(x ᵥ* P) j=(yesWeight z u:ℝ) at hf
    linarith [mul_lt_mul_of_pos_left (hv.trans_le (hg j)) hdpos]
  refine ⟨z,⟨hz0,fun u => ?_⟩,?_⟩
  · rw [hsum]; constructor
    · exact fun hu => (better u hu).le
    · intro ha; by_contra hno
      have hb := better _ (not_not.mp (fun hh => hno ((hd u).mpr hh)))
      rw [complement_yes,hsum,Int.cast_sub] at hb
      linarith
  · rw [hsum]; exact hbound.trans (Upper.heightBound_mono _ (min_le_left ..))

public theorem certified_total_le [Nonempty ι] {w : ι → ℤ} (h : Certified w) :
    ((∑ i,w i:ℤ):ℝ) ≤ Upper.heightBound 1 (Fintype.card ι) := by
  obtain ⟨z,hz,hb⟩ := bounded_majority h.majority h.selfDual
  exact (by exact_mod_cast (h.minimal z _ hz).1 : ((∑ i,w i:ℤ):ℝ) ≤ ((∑ i,z i:ℤ):ℝ)) |>.trans hb
end Patience.Voting
