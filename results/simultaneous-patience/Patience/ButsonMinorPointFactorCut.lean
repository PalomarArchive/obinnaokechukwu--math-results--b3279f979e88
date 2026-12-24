module
public import Patience.ButsonAnalyticCircle
public import Mathlib.Data.Nat.MaxPrimeFac

/-! # Ordered first-crossing factorization for the degree-one minor estimate

Harper, Compos. Math. 152 (2016), §3, partitions a smooth integer at
the first product of its smallest factors exceeding a positive threshold.
The exact cutoff can be real. Both the enumeration and its uniqueness
are needed for the source double sum. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private def cut (T : ℝ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | p :: ps =>
    if T < (p:ℝ) then ([p], ps)
    else let w := cut (T/(p:ℝ)) ps
         (p::w.1,w.2)

private theorem prod_ge_one {L : List ℕ} (hL : ∀ p ∈ L, 0<p) : 1 ≤ L.prod := by
  have hne : L.prod ≠ 0 := fun h => (hL 0 (List.prod_eq_zero_iff.mp h)).false
  omega

private theorem dropLast_prod {L : List ℕ} (hn : L ≠ []) :
    L.dropLast.prod * L.getLast hn = L.prod := by
  simpa only [List.prod_append,List.prod_cons,List.prod_nil,mul_one] using
    congrArg List.prod (List.dropLast_append_getLast hn)

/-- Characterization of the first prefix whose product exceeds the real
threshold; the preceding prefix is still below or at the threshold. -/
private def IsCross (T : ℝ) (L : List ℕ) (w : List ℕ × List ℕ) : Prop :=
  w.1 ++ w.2 = L ∧ (w.1.dropLast.prod : ℝ) ≤ T ∧ T < (w.1.prod : ℝ)

private theorem cut_isCross (T : ℝ) (L : List ℕ) (hL : ∀ p ∈ L, 0<p)
    (hT : 1≤T) (ht : T < (L.prod:ℝ)) : IsCross T L (cut T L) := by
  induction L generalizing T with
  | nil => simp at ht; linarith
  | cons p ps ih =>
    have hp0 : (0:ℝ)<p := by exact_mod_cast hL p (by simp)
    have hps (q : ℕ) (hq : q∈ps) : 0<q := hL q (by simp [hq])
    have ht' : T < (p:ℝ)*(ps.prod:ℝ) := by simpa only [List.prod_cons,Nat.cast_mul] using ht
    by_cases h : T<(p:ℝ)
    · simp [cut, IsCross, h, hT]
    · have hr : 1≤T/(p:ℝ) := (le_div_iff₀ hp0).2 (by simpa using le_of_not_gt h)
      obtain ⟨ha,hb,hc⟩ := ih (T/(p:ℝ)) hps hr ((div_lt_iff₀ hp0).2 (by simpa only [mul_comm] using ht'))
      have hn : (cut (T/(p:ℝ)) ps).1 ≠ [] := by
        intro hz
        rw [hz] at hc
        simp at hc
        linarith
      simp only [cut,ite_eq_right h,IsCross,List.cons_append,
        List.dropLast_cons_of_ne_nil hn,List.prod_cons,Nat.cast_mul]
      refine ⟨congrArg (List.cons p) ha, ?_, ?_⟩
      · exact (mul_comm (p:ℝ) _).trans_le ((le_div_iff₀ hp0).1 hb)
      · exact ((div_lt_iff₀ hp0).1 hc).trans_le (le_of_eq (mul_comm _ _))

private theorem eq_cut_of_isCross (T : ℝ) (L : List ℕ) (hL : ∀ p ∈ L, 0<p)
    (hT : 1≤T) (w : List ℕ × List ℕ) (hw : IsCross T L w) : w = cut T L := by
  induction L generalizing T w with
  | nil =>
    rcases w with ⟨a,b⟩
    obtain ⟨he,_,ht⟩ := hw
    have hn : a = [] := (List.append_eq_nil_iff.mp he).1
    simp [hn] at ht
    linarith
  | cons p ps ih =>
    rcases w with ⟨a,b⟩
    obtain ⟨he,hd,ht⟩ := hw
    change a++b=p::ps at he
    cases a with
    | nil =>
      simp at ht
      linarith
    | cons q qs =>
      obtain ⟨hpq,htail⟩ := List.cons.inj he
      subst q
      have hp0 : (0:ℝ)<p := by exact_mod_cast hL p (by simp)
      have hps (q : ℕ) (hq : q∈ps) : 0<q := hL q (by simp [hq])
      cases qs with
      | nil =>
        have h : T<(p:ℝ) := by simpa using ht
        change b=ps at htail
        simp [cut,h,htail]
      | cons q qs =>
        change (((p::q::qs : List ℕ).dropLast.prod:ℕ):ℝ) ≤ T at hd
        rw [List.dropLast_cons_cons,List.prod_cons,Nat.cast_mul] at hd
        have hm : (1:ℝ)≤((q::qs : List ℕ).dropLast.prod : ℝ) := by
          exact_mod_cast prod_ge_one (fun k hk => hps k (htail ▸ List.mem_append_left _
            (List.mem_of_mem_dropLast hk)))
        have hpT : (p:ℝ)≤T := by
          have h := mul_le_mul_of_nonneg_left hm hp0.le
          linarith
        have hr : 1≤T/(p:ℝ) := (le_div_iff₀ hp0).2 (by simpa using hpT)
        have hcut : IsCross (T/(p:ℝ)) ps (q::qs,b) := by
          refine ⟨htail,(le_div_iff₀ hp0).2 ?_,(div_lt_iff₀ hp0).2 ?_⟩
          · rwa [mul_comm]
          · change T < (((p::q::qs : List ℕ).prod:ℕ):ℝ) at ht
            simpa only [List.prod_cons,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using ht
        have hh := ih (T/(p:ℝ)) hps hr (q::qs,b) hcut
        simp only [cut,ite_eq_right (not_lt_of_ge hpT)]
        rw [← hh]

/-- Positive integer factor pairs in the exact first-crossing split. The
right-side condition is Harper's P(m)≤p(n), vacuous when n=1. -/
def orderedFactorAt (T : ℝ) (m n : ℕ) : Prop :=
  0<n ∧ T < (m:ℝ) ∧ ((m/m.maxPrimeFac : ℕ):ℝ) ≤ T ∧
    ∀ q : ℕ, q.Prime → q∣n → m.maxPrimeFac≤q

private theorem factors_eq_of_sorted {a : List ℕ} (hp : ∀ p ∈ a, p.Prime)
    (hs : a.Pairwise (·≤·)) : a = a.prod.primeFactorsList :=
  (Nat.primeFactorsList_unique rfl hp).eq_of_pairwise' hs (Nat.primeFactorsList_sorted _).pairwise

private theorem last_factor_div {m : ℕ} (hm : 1<m) :
    (m.primeFactorsList.dropLast).prod = m/m.maxPrimeFac := by
  have hL := (Nat.primeFactorsList_ne_nil _).2 hm
  have he := dropLast_prod hL
  rw [Nat.prod_primeFactorsList (by omega)] at he
  have hlast : m.primeFactorsList.getLast hL = m.maxPrimeFac := by
    simp [Nat.maxPrimeFac,List.getLast?_eq_getLast_of_ne_nil hL]
  rw [hlast] at he
  calc
    _ = ((m.primeFactorsList.dropLast).prod*m.maxPrimeFac)/m.maxPrimeFac :=
      (Nat.mul_div_cancel _ (Nat.prime_maxPrimeFac_of_one_lt hm).pos).symm
    _ = _ := congrArg (·/m.maxPrimeFac) he

/-- The unique ordered first-crossing factorization from Harper §3.
The source uses T=qLy, and the same statement is used for interval/AP splits. -/
theorem existsUnique_orderedFactorAt (T : ℝ) (z : ℕ) (hT : 1≤T) (hz : T<(z:ℝ)) :
    ∃! w : ℕ×ℕ, w.1*w.2=z ∧ orderedFactorAt T w.1 w.2 := by
  let L := z.primeFactorsList
  let w := cut T L
  have hz0 : z≠0 := by intro h; simp [h] at hz; linarith
  have hzprod : L.prod=z := Nat.prod_primeFactorsList hz0
  have hn (p : ℕ) (hp : p∈L) : 0<p := (Nat.prime_of_mem_primeFactorsList hp).pos
  obtain ⟨he,hd,ht⟩ := cut_isCross T L hn hT (hzprod ▸ hz)
  have hA (p : ℕ) (hp : p∈w.1) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (he ▸ List.mem_append_left _ hp)
  have hB (p : ℕ) (hp : p∈w.2) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (he ▸ List.mem_append_right _ hp)
  have hs : (w.1++w.2).Pairwise (·≤·) := he ▸ (Nat.primeFactorsList_sorted z).pairwise
  obtain ⟨hsa,hsb,hcross⟩ := List.pairwise_append.mp hs
  have ea := factors_eq_of_sorted hA hsa
  have eb := factors_eq_of_sorted hB hsb
  have hfa : 1<w.1.prod := by exact_mod_cast hT.trans_lt ht
  have hfb : 0<w.2.prod := (prod_ge_one (fun p hp => (hB p hp).pos))
  have hfp : w.1.prod*w.2.prod=z := by rw [← List.prod_append,he,hzprod]
  refine ⟨(w.1.prod,w.2.prod),⟨hfp,hfb,ht,?_,?_⟩,?_⟩
  · rwa [← last_factor_div hfa,← ea]
  · intro q hq hqd
    have hm : w.1.prod.maxPrimeFac ∈ w.1 := by
      have hh : w.1.prod.maxPrimeFac ∈ w.1.prod.primeFactorsList :=
        (Nat.mem_primeFactorsList (by omega)).2
          ⟨Nat.prime_maxPrimeFac_of_one_lt hfa,Nat.maxPrimeFac_dvd⟩
      exact (congrArg (fun L => w.1.prod.maxPrimeFac ∈ L) ea).mpr hh
    have hqb : q∈w.2 := by
      rw [eb]
      exact (Nat.mem_primeFactorsList hfb.ne').2 ⟨hq,hqd⟩
    exact hcross _ hm _ hqb
  · rintro ⟨m,n⟩ ⟨hmn,hnb,hmT,hdT,hord⟩
    have hm : 1<m := by exact_mod_cast hT.trans_lt hmT
    have hpair : m.primeFactorsList ++ n.primeFactorsList = L := by
      have hperm := Nat.perm_primeFactorsList_mul (by omega : m≠0) hnb.ne'
      rw [hmn] at hperm
      apply hperm.symm.eq_of_pairwise' _ (Nat.primeFactorsList_sorted z).pairwise
      apply List.pairwise_append.mpr
      refine ⟨(Nat.primeFactorsList_sorted m).pairwise,(Nat.primeFactorsList_sorted n).pairwise,?_⟩
      intro p hp q hq
      exact (Nat.le_maxPrimeFac (by omega) (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp)).trans
        (hord q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
    have hc : IsCross T L (m.primeFactorsList,n.primeFactorsList) := by
      refine ⟨hpair,?_,?_⟩
      · simpa only [last_factor_div hm] using hdT
      · simpa only [Nat.prod_primeFactorsList (by omega : m≠0)] using hmT
    have eq := eq_cut_of_isCross T L hn hT _ hc
    simpa only [Nat.prod_primeFactorsList (by omega : m≠0),Nat.prod_primeFactorsList hnb.ne'] using
      (congrArg (fun ab : List ℕ × List ℕ => (ab.1.prod,ab.2.prod)) eq)

end
end Patience.Sharp
