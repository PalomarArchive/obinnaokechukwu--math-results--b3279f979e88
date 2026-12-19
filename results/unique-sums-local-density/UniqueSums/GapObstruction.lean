module

public import UniqueSums.GapCounting

@[expose] public section

/-! # The logarithm cannot be replaced by little-o
Keep just M successive shells over the common cell length 2^(sM), choosing the fixed
integer s with (1−α)(s+1)≤s. This is a shorter diagonal than in the text, but its
harmonic mass is uniformly positive. The same geometric bound pays the rounding. -/
namespace UniqueSums
open scoped BigOperators Classical

theorem logarithmic_gap_obstruction {r : ℕ} (hr : 2≤r) {A : Fin r→Set ℕ} {α : Fin r→ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i,α i=1) (hreg : Regular A α) (hu : UniqueSumsFamily A)
    (i : Fin r) : ¬ GapLittle (A i) (α i) := by
  classical
  intro little
  let g:=1-α i
  have hg : 0<g := by dsimp [g]; linarith [exponent_lt_one hr ha hs i]
  obtain ⟨s',Hs⟩:=exists_nat_gt (g/(α i))
  let s:=s'+1
  have Hs' : g*((s:ℝ)+1)≤s := by
    have h := (div_lt_iff₀ (ha i)).mp Hs
    dsimp [g,s] at *; push_cast; nlinarith [ha i]
  obtain ⟨n₀,K,hK,short⟩:=finite_short_differences hr ha hs hreg hu i
  obtain ⟨R,hR,geo⟩:=geometric_floor_loss hg
  let ε:=1/(4*((s:ℝ)+1)*(K+R))
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨n₁,hcell⟩:=small_gap_cell_counts hg (regular_unbounded hreg i) little he
  obtain ⟨n₂,hn₂⟩:=exists_nat_gt (1/ε)
  let M:=max n₀ (max n₁ n₂)+1
  let h:=s*M
  let t:=h+M
  let I:=Finset.Ioc h t
  let w (n : ℕ):=(2:ℝ)^(g*n-(h:ℝ))
  let d (n : ℕ):=⌈ε*n*(2:ℝ)^(g*n)⌉₊
  let m (n : ℕ):=(2:ℕ)^h/d n
  have hM : 0<M := by dsimp [M]; omega
  have hMh : M≤h := by dsimp [h,s]; rw [Nat.add_mul,one_mul]; omega
  have ht : (t:ℝ)=((s:ℝ)+1)*M := by dsimp [t,h]; push_cast; ring
  have hull (n) (hn : n∈I) : M≤n ∧ h<n ∧ n≤t := by
    obtain ⟨H,H'⟩:=Finset.mem_Ioc.mp hn
    exact ⟨hMh.trans H.le,H,H'⟩
  have paid : ∑ n ∈ I,w n*(m n)≤K := by
    apply short
    · intro n hn; exact ⟨(by dsimp [M] at *; omega : n₀≤M).trans (hull n hn).1,(hull n hn).2.1⟩
    · intro n hn j hj hj'
      apply hcell n ((by dsimp [M]; omega : n₁≤M).trans (hull n hn).1) h (hull n hn).2.1 j hj hj'
  have err : ∑ n ∈ I,w n≤R := by
    apply geo; intro n hn
    have H := mul_le_mul_of_nonneg_left (by exact_mod_cast (hull n hn).2.2 : (n:ℝ)≤t) hg.le
    rw [ht,←mul_assoc] at H
    exact H.trans (by simpa [h] using mul_le_mul_of_nonneg_right Hs' (Nat.cast_nonneg M))
  have dupper (n) (hn : n∈I) : (d n:ℝ)≤2*ε*n*(2:ℝ)^(g*n) := by
    have hNM : n₂≤n := (by dsimp [M]; omega : n₂≤M).trans (hull n hn).1
    have h1 : 1≤ε*n := by
      have hq := (div_lt_iff₀ he).mp hn₂
      have hx := mul_le_mul_of_nonneg_right (by exact_mod_cast hNM : (n₂:ℝ)≤n) he.le
      linarith
    have hp : (1:ℝ)≤(2:ℝ)^(g*n) := Real.one_le_rpow (by norm_num) (mul_nonneg hg.le (Nat.cast_nonneg n))
    have hG := one_le_mul_of_one_le_of_one_le h1 hp
    have H := (Nat.ceil_lt_add_one (by positivity : 0≤ε*n*(2:ℝ)^(g*n))).le
    dsimp [d]; linarith
  have each (n) (hn : n∈I) : (1:ℝ)≤(w n*(m n)+w n)*(2*ε*t) := by
    have hnp : 0<(n:ℝ) := by exact_mod_cast (hM.trans_le (hull n hn).1)
    have hdp : 0<d n := Nat.ceil_pos.mpr (by positivity)
    have hx : (2:ℕ)^h < (m n+1)*d n := (Nat.div_lt_iff_lt_mul hdp).mp (by dsimp [m]; omega)
    have H₁ : (2:ℝ)^h ≤ ((m n:ℝ)+1)*(2*ε*n*(2:ℝ)^(g*n)) :=
      (by exact_mod_cast hx.le : (2:ℝ)^h≤((m n:ℝ)+1)*(d n)).trans
        (mul_le_mul_of_nonneg_left (dupper n hn) (by positivity))
    have hw : w n*(2:ℝ)^h=(2:ℝ)^(g*n) := by
      dsimp [w]; rw [Real.rpow_sub (by norm_num : 0<(2:ℝ)),Real.rpow_natCast,div_mul_cancel₀ _ (by positivity)]
    have H₂ : (1:ℝ)≤(w n*(m n)+w n)*(2*ε*n) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^h)
      calc (1:ℝ)*2^h ≤ _ := (one_mul _).le.trans H₁
           _ = (w n*m n+w n)*(2*ε*n)*(2:ℝ)^h := by linear_combination -((m n:ℝ)+1)*(2*ε*n)*hw
    apply H₂.trans
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast (hull n hn).2.2) (by positivity))
    dsimp [w]; positivity
  have H₁ := Finset.sum_le_sum each
  have hcard : I.card=M := by simp [I,t]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hcard,←Finset.sum_mul,Finset.sum_add_distrib] at H₁
  have H₂ : (M:ℝ)≤(K+R)*(2*ε*t) := H₁.trans (mul_le_mul_of_nonneg_right (add_le_add paid err) (by positivity))
  rw [ht] at H₂
  have hfin : (K+R)*(2*ε*(((s:ℝ)+1)*M))=(M:ℝ)/2 := by dsimp [ε]; field_simp; norm_num
  rw [hfin] at H₂
  linarith [show 0<(M:ℝ) by exact_mod_cast hM]

theorem sharp_logarithmic_gaps {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i,α i=1) :
    (∃ A : Fin r→Set ℕ,Regular A α ∧ UniqueSumsFamily A ∧ ∀ i,GapUpper (A i) (α i)) ∧
    ∀ A : Fin r→Set ℕ, Regular A α → UniqueSumsFamily A → ∀ i,¬ GapLittle (A i) (α i) :=
  ⟨logarithmic_gaps_attainable hr ha hs, fun _ hreg hu i => logarithmic_gap_obstruction hr ha hs hreg hu i⟩

end UniqueSums
