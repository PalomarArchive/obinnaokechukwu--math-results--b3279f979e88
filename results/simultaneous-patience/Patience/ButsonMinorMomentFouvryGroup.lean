module
public import Patience.ButsonMinorMomentFouvryDyadic

/-! Exact grouping of the crossing triples into the source
prime-indexed variable-tail rows. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The actual finite set of crossing primes that can contribute. -/
def fouvryPrimeIndices (X : ℕ) (y : ℝ) : Finset ℕ :=
  (Icc 1 X).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)≤y)

private theorem fouvryTriple_mem_of {X : ℕ} {y T : ℝ} {m p h : ℕ}
    (hT : 1≤T) (hw : fouvryOrderedTriple T m p h) (hsm : m*p*h∈friables X y) :
    (m,p,h)∈fouvryOrderedTriples X y T := by
  classical
  obtain ⟨hp,hm,hh,hpre,hcross,hmax,hsort⟩ := hw
  have hfac : (m*p).maxPrimeFac=p := by
    rw [Nat.maxPrimeFac_mul hm.ne' hp.ne_zero,hp.maxPrimeFac_eq_self,max_eq_right hmax]
  have hX := (mem_friables_iff.mp hsm).1
  obtain ⟨hs1,hs2⟩ := (friables_mul_mem_iff hX).mp hsm
  have hlarge : T<((m*p*h:ℕ):ℝ) := by
    apply hcross.trans_le
    exact_mod_cast (Nat.le_mul_of_pos_right (m*p) hh)
  have hB0 : ⌊T⌋₊ < m*p*h := (Nat.floor_lt (by linarith)).mpr hlarge
  have hB : (⌊T⌋₊+1:ℝ)≤(m*p:ℕ)* (h:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hB0
  have hor : orderedFactorAt T (m*p) h := by
    refine ⟨hh,hcross,?_,?_⟩
    · rw [hfac,Nat.mul_div_cancel _ hp.pos]
      exact hpre
    · simpa only [hfac] using hsort
  refine mem_image.mpr ⟨(m*p,h),mem_filter.mpr ⟨mem_product.mpr ⟨hs1,hs2⟩,hB,hX,hor⟩,?_⟩
  simp [fouvryTripleOf,hfac,Nat.mul_div_cancel _ hp.pos]

private theorem fouvryShellCoeff_eq_one_iff (X p : ℕ) (y : ℝ) (h : ℕ) :
    fouvryShellCoeff X p y h=1 ↔ h∈friables X y ∧ (∀ r : ℕ, r.Prime → r∣h → p≤r) := by
  classical
  unfold fouvryShellCoeff
  split <;> simp_all

private theorem fouvry_row_mem_iff {X : ℕ} {y T : ℝ} {p m h : ℕ} (hT : 1≤T) :
    (m,p,h)∈fouvryOrderedTriples X y T ↔
      p∈fouvryPrimeIndices X y ∧ m∈Icc 1 X ∧ h∈range (X+1) ∧
      h < fouvryShellLength X p y T m ∧ fouvryShellCoeff X p y h=1 := by
  classical
  constructor
  · intro hw
    obtain ⟨hw',hsm,hpy⟩ := fouvryOrderedTriples_spec hT hw
    obtain ⟨hp,hm,hh,hpre,hcross,hmax,hsort⟩ := hw'
    have hX := (mem_friables_iff.mp hsm).1
    obtain ⟨hs1,hs2⟩ := (friables_mul_mem_iff hX).mp hsm
    have hmp := (mem_friables_iff.mp hs1).1
    obtain ⟨hsm',_⟩ := (friables_mul_mem_iff hmp).mp hs1
    have hmX := (mem_friables_iff.mp hsm').1
    have hhX := (mem_friables_iff.mp hs2).1
    have hpX : p≤X := (Nat.le_mul_of_pos_left p hm).trans hmp
    have hlen : h<fouvryShellLength X p y T m := by
      have hmcond : m∈friables X y ∧ (m:ℝ)≤T ∧ T<((m*p:ℕ):ℝ) ∧ m.maxPrimeFac≤p :=
        ⟨hsm',hpre,hcross,hmax⟩
      rw [fouvryShellLength,ite_eq_left hmcond]
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hm hp.pos)).mpr
        (show h*(m*p)≤X by rw [mul_comm h]; exact hX))
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpX⟩,hp,hpy⟩,
      mem_Icc.mpr ⟨hm,hmX⟩,mem_range.mpr (Nat.lt_succ_of_le hhX),hlen,
      (fouvryShellCoeff_eq_one_iff X p y h).mpr ⟨hs2,hsort⟩⟩
  · rintro ⟨hp,hm,_,hlen,hcoeff⟩
    obtain ⟨_,hp',hpy⟩ := mem_filter.mp hp
    obtain ⟨hs2,hsort⟩ := (fouvryShellCoeff_eq_one_iff X p y h).mp hcoeff
    obtain ⟨_,hh,_⟩ := mem_friables_iff.mp hs2
    unfold fouvryShellLength at hlen
    split at hlen
    · rename_i hmcond
      obtain ⟨hsm,hpre,hcross,hmax⟩ := hmcond
      have hpos : 0<m*p := Nat.mul_pos (mem_Icc.mp hm).1 hp'.pos
      have hprod : m*p*h≤X := by
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hpos).mp (Nat.le_of_lt_succ hlen)
      have hmp : m*p≤X := (Nat.le_mul_of_pos_right _ hh).trans hprod
      have hps : p∈friables X y := by
        refine mem_friables_iff.mpr ⟨(Nat.le_mul_of_pos_left p (mem_Icc.mp hm).1).trans hmp,hp'.pos,?_⟩
        intro r hr hrd
        simpa [(Nat.prime_dvd_prime_iff_eq hr hp').mp hrd] using hpy
      have hsm' := (friables_mul_mem_iff hmp).mpr ⟨hsm,hps⟩
      exact fouvryTriple_mem_of hT ⟨hp',(mem_Icc.mp hm).1,hh,hpre,hcross,hmax,hsort⟩
        ((friables_mul_mem_iff hprod).mpr ⟨hsm',hs2⟩)
    · omega

private theorem fouvryShellLength_le (X p : ℕ) (y T : ℝ) (m : ℕ) :
    fouvryShellLength X p y T m≤X+1 := by
  unfold fouvryShellLength
  split
  · exact Nat.succ_le_succ (Nat.div_le_self _ _)
  · exact Nat.zero_le _

/-- Exact source prime grouping of the true upper friable rational
wave, with no loss of multiplicities and no omitted row restrictions. -/
theorem fouvryRationalUpper_eq_rows (X : ℕ) (y T : ℝ) (a q : ℕ) (hT : 1≤T) :
    (∑ n∈(friables X y).filter (fun n : ℕ => T<(n:ℝ)),
      smoothCircleChar ((n:ℝ)*(a:ℝ)/(q:ℝ))) =
      ∑ p∈fouvryPrimeIndices X y, ∑ m∈Icc 1 X,
        ∑ h∈range (fouvryShellLength X p y T m),
          fouvryShellCoeff X p y h * smoothCircleChar (((m*p*h:ℕ):ℝ)*(a:ℝ)/(q:ℝ)) := by
  classical
  let S := (fouvryPrimeIndices X y ×ˢ (Icc 1 X ×ˢ range (X+1))).filter (fun t =>
    t.2.2 < fouvryShellLength X t.1 y T t.2.1 ∧ fouvryShellCoeff X t.1 y t.2.2=1)
  let f (t : ℕ×ℕ×ℕ) : ℂ := smoothCircleChar (((t.2.1*t.1*t.2.2:ℕ):ℝ)*(a:ℝ)/(q:ℝ))
  rw [←fouvryOrderedTriples_sum X y T hT]
  calc
    _ = ∑ t∈S, f t := by
      refine sum_bij' (fun t _ => (t.2.1,t.1,t.2.2)) (fun t _ => (t.2.1,t.1,t.2.2))
        ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      · intro t ht
        obtain ⟨hp,hm,hh,hl,hc⟩ := (fouvry_row_mem_iff hT).mp ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hm,hh⟩⟩,hl,hc⟩
      · intro t ht
        obtain ⟨hmem,hl,hc⟩ := mem_filter.mp ht
        obtain ⟨hp,hmh⟩ := mem_product.mp hmem
        obtain ⟨hm,hh⟩ := mem_product.mp hmh
        exact (fouvry_row_mem_iff hT).mpr ⟨hp,hm,hh,hl,hc⟩
    _ = _ := by
      simp only [S,f,sum_filter,sum_product]
      refine sum_congr rfl (fun p _ => sum_congr rfl (fun m _ => ?_))
      have hsub : (range (X+1)).filter (fun h => h<fouvryShellLength X p y T m) =
          range (fouvryShellLength X p y T m) := by
        ext h
        simp only [mem_filter,mem_range]
        have := fouvryShellLength_le X p y T m
        omega
      rw [←hsub,Finset.sum_filter]
      refine sum_congr rfl (fun h _ => ?_)
      by_cases hh : h<fouvryShellLength X p y T m <;>
        by_cases hc : h∈friables X y ∧ (∀ r : ℕ, r.Prime → r∣h → p≤r) <;>
          simp [hh,hc,fouvryShellCoeff]

end
end Patience.Sharp
