module

public import UniqueSums.GapDepth

@[expose] public section

/-! # Dyadic meshes control actual consecutive gaps
A gap crossing a shell boundary costs at most its two adjacent cell lengths. -/
namespace UniqueSums
open scoped BigOperators Classical

def Consecutive (A : Set ℕ) (a b : ℕ) : Prop :=
  a∈A ∧ b∈A ∧ a<b ∧ ∀ x∈A,a<x → b≤x

noncomputable def gapScale (α : ℝ) (a : ℕ) : ℝ := (a:ℝ)^(1-α)*Real.log a

def GapUpper (A : Set ℕ) (α : ℝ) : Prop :=
  ∃ C>(0:ℝ),∃ a₀ : ℕ,∀ a b : ℕ,a₀≤a → Consecutive A a b → (b-a:ℕ)≤C*gapScale α a

theorem next_mesh_point (A : Set ℕ) (a n k l : ℕ) (hn : 1≤n)
    (ha : 2^(n-1)≤a) (ha' : a<2^n) (hk : 1≤k) (hkn : k≤n) (hl : 1≤l) (hln : l≤n+1)
    (H : ∀ j,2^(k-1)≤j → j<2^k → (dyadicCell A n k j).Nonempty)
    (H' : ∀ j,2^(l-1)≤j → j<2^l → (dyadicCell A (n+1) l j).Nonempty) :
    ∃ b∈A, a<b ∧ b-a≤2*2^(n-k)+2^(n+1-l) := by
  let w:=(2:ℕ)^(n-k)
  let j:=a/w+1
  have hw : 0<w := by positivity
  have hp : 2^k*w=2^n := by dsimp [w]; rw [←pow_add, show k+(n-k)=n by omega]
  have hp' : 2^(k-1)*w=2^(n-1) := by dsimp [w]; rw [←pow_add,show k-1+(n-k)=n-1 by omega]
  have hjlo : 2^(k-1)≤j := by
    have h : 2^(k-1)≤a/w := (Nat.le_div_iff_mul_le hw).mpr (hp' ▸ ha); dsimp [j]; omega
  have hjhi : j≤2^k := by
    have h : a/w<2^k := (Nat.div_lt_iff_lt_mul hw).mpr (hp ▸ ha'); dsimp [j]; omega
  have hnext : a<j*w := (Nat.div_lt_iff_lt_mul hw).mp (by dsimp [j]; omega)
  have hbefore : j*w≤a+w := by
    dsimp [j]; rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  by_cases ht : j<2^k
  · obtain ⟨b,hb⟩:=H j hjlo ht
    obtain ⟨hz,haA⟩:=Finset.mem_filter.mp hb; obtain ⟨hb1,hb2⟩:=Finset.mem_Ico.mp hz
    change j*w≤b at hb1; change b<(j+1)*w at hb2
    rw [Nat.add_mul,one_mul] at hb2
    refine ⟨b,haA,hnext.trans_le hb1,?_⟩
    have hB : b ≤ a+(w+w) := hb2.le.trans ((Nat.add_le_add_right hbefore w).trans_eq (Nat.add_assoc ..))
    exact (Nat.sub_le_iff_le_add.mpr (by simpa only [two_mul,Nat.add_comm a] using hB) : b-a≤2*w).trans (Nat.le_add_right ..)
  · obtain ⟨b,hb⟩:=H' (2^(l-1)) le_rfl (Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨hz,haA⟩:=Finset.mem_filter.mp hb; obtain ⟨hb1,hb2⟩:=Finset.mem_Ico.mp hz
    have hL : (2:ℕ)^(l-1)*2^(n+1-l)=2^n := by rw [←pow_add,show l-1+(n+1-l)=n by omega]
    rw [hL] at hb1; rw [Nat.add_mul,one_mul,hL] at hb2
    have haB : 2^n≤a+w := by
      have heq : j=2^k := by omega
      rw [heq,hp] at hbefore
      exact hbefore
    refine ⟨b,haA,ha'.trans_le hb1,?_⟩
    change b-a≤2*w+2^(n+1-l)
    omega

theorem mesh_gap_upper {A : Set ℕ} {α C : ℝ} (hg : 0<1-α) (hC : 0<C) (n₀ : ℕ)
    (hm : ∀ n≥n₀,∃ k : ℕ, 1≤k ∧ k≤n ∧ (2:ℝ)^(n-k)≤C*n*(2:ℝ)^((1-α)*n) ∧
      ∀ j,2^(k-1)≤j → j<2^k → (dyadicCell A n k j).Nonempty) : GapUpper A α := by
  let g:=1-α
  let L:=Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  let q:=(2:ℝ)^g
  have hq : 0<q := by positivity
  have hq' : 1<q := Real.one_lt_rpow (by norm_num) hg
  let K:=(2*C+C*2*q)*q*(2/L)
  refine ⟨K,by dsimp [K]; positivity,2^(max n₀ 1),?_⟩
  intro a b ha hab
  have ha1 : 1≤(a:ℝ) := by exact_mod_cast (Nat.one_le_two_pow.trans ha)
  obtain ⟨u,hu₀,hu₁⟩:=exists_nat_pow_near ha1 (by norm_num : (1:ℝ)<2)
  have hmin : max n₀ 1≤u := by
    by_contra! H
    have h:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show u+1≤max n₀ 1 by omega)
    have ha' : (2:ℝ)^(max n₀ 1)≤a := by exact_mod_cast ha
    linarith
  let n:=u+1
  obtain ⟨k,hk,hkn,hw,HC⟩:=hm n (by dsimp [n]; omega)
  obtain ⟨l,hl,hln,hw',HC'⟩:=hm (n+1) (by dsimp [n]; omega)
  obtain ⟨x,hxA,hax,hx⟩:=next_mesh_point A a n k l (by dsimp [n]; omega)
    (by dsimp [n]; simpa using (show (2:ℕ)^u≤a by exact_mod_cast hu₀))
    (by exact_mod_cast hu₁) hk hkn hl hln HC HC'
  have hb:=hab.2.2.2 x hxA hax
  have hn : (n:ℝ)≤2*(u:ℝ) := by
    have : (1:ℝ)≤u := by exact_mod_cast (show 1≤u by omega)
    dsimp [n]; push_cast; linarith
  have hlog : (u:ℝ)*L≤Real.log a := by
    have H:=Real.log_le_log (by positivity : 0<(2:ℝ)^u) hu₀
    simpa [Real.log_pow,L] using H
  have hgn : (2:ℝ)^(g*n)≤q*(a:ℝ)^g := by
    have h := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^u) hu₀ hg.le
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)] at h
    dsimp only [n]; push_cast
    rw [show g*((u:ℝ)+1)=g+(u:ℝ)*g by ring,Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left h hq.le
  have hstep : (2:ℝ)^(g*(n+1:ℕ))=q*(2:ℝ)^(g*n) := by
    push_cast; rw [show g*((n:ℝ)+1)=g+g*n by ring,Real.rpow_add (by norm_num)]
  change _≤C*(n+1:ℕ)*(2:ℝ)^(g*(n+1:ℕ)) at hw'
  rw [hstep] at hw'; push_cast at hw'
  have hnc : (n:ℝ)+1≤2*n := by
    have : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
    linarith
  have H₀ : ((b-a:ℕ):ℝ)≤2*(2:ℝ)^(n-k)+2^(n+1-l) := by exact_mod_cast (Nat.le_trans (Nat.sub_le_sub_right hb a) hx)
  have H₁ : ((b-a:ℕ):ℝ)≤(2*C+C*2*q)*(n:ℝ)*(2:ℝ)^(g*n) := by
    have H₂:=mul_le_mul_of_nonneg_right hnc (by positivity : 0≤C*(q*(2:ℝ)^(g*n)))
    linarith only [H₀,hw,hw',H₂]
  have hnl : (n:ℝ)≤(2/L)*Real.log a := by apply (le_of_mul_le_mul_right _ hL); field_simp; nlinarith [mul_le_mul_of_nonneg_right hn hL.le]
  have H₃:=mul_le_mul hnl hgn (Real.rpow_nonneg (by norm_num) _) (by positivity : 0≤2/L*Real.log a)
  calc ((b-a:ℕ):ℝ) ≤ _ := H₁
       _ ≤ (2*C+C*2*q)*((2/L*Real.log a)*(q*(a:ℝ)^g)) := by
         rw [mul_assoc]; apply mul_le_mul_of_nonneg_left H₃; positivity
       _ = _ := by dsimp [K,gapScale,g]; ring

theorem logarithmic_gaps_attainable {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i,α i=1) :
    ∃ A : Fin r→Set ℕ, Regular A α ∧ UniqueSumsFamily A ∧ ∀ i, GapUpper (A i) (α i) := by
  have hb:=exponent_lt_one hr ha hs
  obtain ⟨A,hR,_⟩:=budget_sufficient hr ha hs (gapDemand α) (gap_budget ha hb)
  obtain ⟨_,hreg,hu,c,hc,hd⟩:=hR
  refine ⟨A,hreg,hu,?_⟩; intro i
  obtain ⟨C,hC,n₀,H⟩:=reciprocal_filled_cells (A:=A i) (ha i) (hb i) hc
    (fun n k j hn hk hd' hj hj' => by simpa [gapDemand,ite_eq_left hd',div_eq_mul_inv] using hd i n k j hn hk hd' hj hj')
  exact mesh_gap_upper (by linarith [hb i]) hC n₀ H
end UniqueSums
