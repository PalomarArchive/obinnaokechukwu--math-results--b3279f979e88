module
public import Patience.ButsonMinorPointFactorCut

/-! The precise ascending first-crossing Vaughan triple from
Fouvry–Tenenbaum, Theorem 13, equation (9.3). -/

@[expose] public section
namespace Patience.Sharp
noncomputable section

/-- Fouvry–Tenenbaum's exact cut n=m·p·h with the crossing prime
kept explicit. The cutoff inequality T<m·p is the source T/p<m. -/
def fouvryOrderedTriple (T : ℝ) (m p h : ℕ) : Prop :=
  p.Prime ∧ 0<m ∧ 0<h ∧ (m:ℝ)≤T ∧ T<((m*p:ℕ):ℝ) ∧ m.maxPrimeFac≤p ∧
    ∀ q : ℕ, q.Prime → q∣h → p≤q

private theorem fouvry_maxPrimeFac {T : ℝ} {m p h : ℕ}
    (hw : fouvryOrderedTriple T m p h) : (m*p).maxPrimeFac=p := by
  obtain ⟨hp,hm,_,_,_,hmp,_⟩ := hw
  rw [Nat.maxPrimeFac_mul hm.ne' hp.ne_zero,hp.maxPrimeFac_eq_self,max_eq_right hmp]

private theorem fouvry_to_orderedPair {T : ℝ} {m p h : ℕ}
    (hw : fouvryOrderedTriple T m p h) : orderedFactorAt T (m*p) h := by
  have he := fouvry_maxPrimeFac hw
  obtain ⟨hp,_,hh,hm,hmp,_,hph⟩ := hw
  refine ⟨hh,hmp,?_,?_⟩
  · rw [he,Nat.mul_div_cancel _ hp.pos]
    exact hm
  · simpa only [he] using hph

/-- The source triple is unique for every positive integer above the
cutoff, including repeated occurrences of the crossing prime. -/
theorem existsUnique_fouvryOrderedTriple (T : ℝ) (z : ℕ) (hT : 1≤T) (hz : T<(z:ℝ)) :
    ∃! w : ℕ×ℕ×ℕ, w.1*w.2.1*w.2.2=z ∧ fouvryOrderedTriple T w.1 w.2.1 w.2.2 := by
  obtain ⟨⟨m,h⟩, ⟨he,hmh⟩,hu⟩ := existsUnique_orderedFactorAt T z hT hz
  obtain ⟨hh,hcross,hbefore,hsort⟩ := hmh
  have hm1 : 1<m := by exact_mod_cast hT.trans_lt hcross
  let p := m.maxPrimeFac
  let b := m/p
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hm1
  have hbp : b*p=m := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hb : 0<b := Nat.div_pos (Nat.le_of_dvd (by omega : 0<m) Nat.maxPrimeFac_dvd) hp.pos
  have hbmax : b.maxPrimeFac≤p := by
    have he' : p = max b.maxPrimeFac p := by
      change m.maxPrimeFac = _
      rw [←hbp,Nat.maxPrimeFac_mul hb.ne' hp.ne_zero,hp.maxPrimeFac_eq_self]
    exact (max_le_iff.mp he'.symm.le).1
  refine ⟨(b,p,h),⟨?_, hp,hb,hh,hbefore,?_,hbmax,hsort⟩,?_⟩
  · change b*p*h=z
    rwa [hbp]
  · rwa [hbp]
  · rintro ⟨c,d,e⟩ ⟨hprod,hw⟩
    have huv : (c*d,e)=(m,h) := hu (c*d,e) ⟨hprod,fouvry_to_orderedPair hw⟩
    have hcd : c*d=m := congrArg Prod.fst huv
    have heh : e=h := congrArg Prod.snd huv
    have hdp : d=p := by
      have h' := fouvry_maxPrimeFac hw
      change (c*d).maxPrimeFac=d at h'
      rwa [hcd,eq_comm] at h'
    have hcp : c=b := by
      have hd' := congrArg (·/p) hcd
      rw [hdp,Nat.mul_div_cancel _ hp.pos] at hd'
      exact hd'
    simp only [hcp,hdp,heh]

end
end Patience.Sharp
