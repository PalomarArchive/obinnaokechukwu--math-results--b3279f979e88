module
public import OrdinalGraphEmbeddings.FractionalCovering
public import OrdinalGraphEmbeddings.IntegralCovering
public import OrdinalGraphEmbeddings.CutNecessity
import all OrdinalGraphEmbeddings.FiniteCuts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Products of finite cut sides, and the exact covering upper bound
by the finite weighted averaging form of the sampling argument. -/

@[expose] public section
open scoped BigOperators
namespace OrdinalGraphEmbeddings
namespace TensorCovering
universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

def misses (H : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  H.filter (fun S => Disjoint T S)

omit [Fintype V] in
theorem misses_insert (H : Finset (Finset V)) (T : Finset V) (i : V) :
    misses H (insert i T) = (misses H T).filter (fun S => i ∉ S) := by
  ext S
  simp only [misses, Finset.mem_filter, Finset.disjoint_insert_left]
  tauto

theorem weighted_miss_step [Nonempty V] (H : Finset (Finset V)) (p : V→ℝ)
    (hp : ∀ i, 0≤p i) (hsum : ∑ i,p i=1) {δ : ℝ}
    (hδ : ∀ S∈H, δ≤∑ i∈S,p i) :
    ∃ i, ((H.filter (fun S=>i∉S)).card : ℝ)≤(1-δ)*H.card := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : V => (H.filter (fun S=>i∉S)).card) Finset.univ_nonempty
  let q := fun i : V => ((H.filter (fun S=>i∉S)).card : ℝ)
  have hlow : q i≤∑ j,p j*q j := by
    calc
      q i = (∑ j,p j)*q i := by rw [hsum,one_mul]
      _ = ∑ j,p j*q i := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (by dsimp only [q]; exact_mod_cast hi j (Finset.mem_univ _)) (hp j))
  have heq : (∑ j,p j*q j) = ∑ S∈H,∑ j∈Sᶜ,p j := by
    simp only [q, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_zero, mul_one]
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp
  have hhigh : (∑ S∈H,∑ j∈Sᶜ,p j)≤(1-δ)*H.card := by
    calc
      _ ≤ ∑ _S∈H,(1-δ) := by
        apply Finset.sum_le_sum
        intro S hS
        have h := Finset.sum_compl_add_sum S p
        rw [hsum] at h
        linarith [hδ S hS]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact ⟨i,hlow.trans (heq ▸ hhigh)⟩

theorem greedy_missed [Nonempty V] (H : Finset (Finset V)) (p : V→ℝ)
    (hp : ∀ i, 0≤p i) (hsum : ∑ i,p i=1) {δ : ℝ} (hδ1 : δ≤1)
    (hδ : ∀ S∈H, δ≤∑ i∈S,p i) (N : ℕ) :
    ∃ T : Finset V, T.card≤N ∧ ((misses H T).card : ℝ)≤(1-δ)^N*H.card := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp [misses]⟩
  | succ N ih =>
    obtain ⟨T,hT,ht⟩ := ih
    obtain ⟨i,hi⟩ := weighted_miss_step (misses H T) p hp hsum
      (fun S hS=>hδ S (Finset.mem_filter.mp hS).1)
    refine ⟨insert i T,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT),?_⟩
    rw [misses_insert]
    calc
      _ ≤ (1-δ)*((misses H T).card : ℝ) := hi
      _ ≤ (1-δ)*((1-δ)^N*H.card) := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hδ1)
      _ = _ := by rw [pow_succ]; ring

theorem greedy_cover_of_small [Nonempty V] (H : Finset (Finset V)) (p : V→ℝ)
    (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1) {δ : ℝ} (hδ1 : δ≤1)
    (hδ : ∀ S∈H,δ≤∑ i∈S,p i) (N : ℕ)
    (hsmall : (1-δ)^N*H.card<1) :
    ∃ T : Finset V,T.card≤N ∧ ∀ S∈H,¬Disjoint T S := by
  obtain ⟨T,hT,hm⟩ := greedy_missed H p hp hsum hδ1 hδ N
  have hk : (misses H T).card=0 := by
    have h := hm.trans_lt hsmall
    have h' : (misses H T).card<1 := by exact_mod_cast h
    omega
  refine ⟨T,hT,fun S hS hs=>?_⟩
  have hm' : S∈misses H T := Finset.mem_filter.mpr ⟨hS,hs⟩
  rw [Finset.card_eq_zero.mp hk] at hm'
  exact Finset.notMem_empty S hm'


/-- A literal Cartesian rectangle, including the unique empty product
at n=0. -/
def rectangle {n : ℕ} (S : Fin n → Finset V) : Finset (Fin n → V) :=
  Fintype.piFinset S

def rectangles (H : Finset (Finset V)) (n : ℕ) : Finset (Finset (Fin n→V)) :=
  (Fintype.piFinset (fun _ : Fin n => H)).image rectangle

omit [Fintype V] in
theorem mem_rectangles {H : Finset (Finset V)} {n : ℕ} {R : Finset (Fin n→V)} :
    R∈rectangles H n ↔ ∃ S : Fin n→Finset V,(∀ j,S j∈H) ∧ rectangle S=R := by
  simp [rectangles,Fintype.mem_piFinset]

omit [Fintype V] in
theorem rectangles_card_le (H : Finset (Finset V)) (n : ℕ) :
    (rectangles H n).card≤H.card^n := by
  unfold rectangles
  exact Finset.card_image_le.trans (by simp)

omit [Fintype V] [DecidableEq V] in
theorem rectangle_nonempty {n : ℕ} {S : Fin n→Finset V} (hS : ∀ j,(S j).Nonempty) :
    (rectangle S).Nonempty := by
  classical
  choose f hf using hS
  exact ⟨f,Fintype.mem_piFinset.mpr hf⟩

omit [Fintype V] in
theorem rectangles_nonempty_edges {H : Finset (Finset V)} (hH : ∀ S∈H,S.Nonempty) (n : ℕ) :
    ∀ R∈rectangles H n,R.Nonempty := by
  intro R hR
  obtain ⟨S,hS,rfl⟩ := mem_rectangles.mp hR
  exact rectangle_nonempty (fun j=>hH _ (hS j))

omit [DecidableEq V] in
theorem product_weights_sum (p : V→ℝ) (hsum : ∑ i,p i=1) (n : ℕ) :
    ∑ x : Fin n→V, ∏ j,p (x j)=1 := by
  have e := Finset.sum_prod_piFinset (Finset.univ : Finset V) (fun _ : Fin n=>p)
  simpa [hsum] using e

omit [Fintype V] [DecidableEq V] in
theorem rectangle_weight {n : ℕ} (S : Fin n→Finset V) (p : V→ℝ) :
    ∑ x∈rectangle S,∏ j,p (x j)=∏ j,∑ i∈S j,p i :=
  (Finset.prod_univ_sum S (fun _=>p)).symm

omit [Fintype V] in
theorem rectangle_weight_lower {H : Finset (Finset V)} {n : ℕ} {R : Finset (Fin n→V)}
    (hR : R∈rectangles H n) (p : V→ℝ) {δ : ℝ} (hδ0 : 0≤δ)
    (hδ : ∀ S∈H,δ≤∑ i∈S,p i) :
    δ^n≤∑ x∈R,∏ j,p (x j) := by
  obtain ⟨S,hS,rfl⟩ := mem_rectangles.mp hR
  rw [rectangle_weight]
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin n=>δ)
    (g:=fun j=>∑ i∈S j,p i) (fun _ _=>hδ0) (fun j _=>hδ _ (hS j)))


/-- The exact ceiling from the manuscript suffices. Repeated weighted
averaging is the conditional-expectation version of its independent
sampling/union-bound proof; no probability existence theorem is assumed. -/
theorem rectangle_upper (H : Finset (Finset V)) (hH : H.Nonempty) (p : V→ℝ)
    (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1) {ρ : ℝ} (hρ : 1≤ρ)
    (hside : ∀ S∈H,1/ρ≤∑ i∈S,p i) (n : ℕ) :
    ∃ T : Finset (Fin n→V),
      T.card≤⌈ρ^n*(1+n*Real.log H.card)⌉₊ ∧ ∀ R∈rectangles H n,¬Disjoint T R := by
  classical
  have hρpos : 0<ρ := by linarith
  have hHpos : 0<(H.card : ℝ) := by exact_mod_cast hH.card_pos
  have hHone : 1≤(H.card : ℝ) := by exact_mod_cast hH.card_pos
  have hlog : 0≤Real.log H.card := Real.log_nonneg hHone
  let N := ⌈ρ^n*(1+n*Real.log H.card)⌉₊
  let δ := (1/ρ)^n
  have hδ0 : 0≤δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    dsimp [δ]
    exact pow_le_one₀ (by positivity : 0≤1/ρ) (by rw [div_le_iff₀ hρpos]; simpa using hρ)
  have hδpow : δ=1/ρ^n := by simp [δ,div_pow]
  let P : (Fin n→V)→ℝ := fun x=>∏ j,p (x j)
  have hP : ∀ x,0≤P x := fun x=>Finset.prod_nonneg (fun j _=>hp (x j))
  have hPsum : ∑ x,P x=1 := product_weights_sum p hsum n
  have hPside : ∀ R∈rectangles H n,δ≤∑ x∈R,P x :=
    fun R hR=>rectangle_weight_lower hR p (by positivity) hside
  have hcard : ((rectangles H n).card : ℝ)≤(H.card : ℝ)^n := by
    exact_mod_cast rectangles_card_le H n
  have hN : ρ^n*(1+n*Real.log H.card)≤(N : ℝ) := Nat.le_ceil _
  have hNδ : 1+n*Real.log H.card≤(N : ℝ)*δ := by
    rw [hδpow, mul_one_div, le_div_iff₀ (pow_pos hρpos _)]
    simpa [mul_comm] using hN
  have hpow : (1-δ)^N≤Real.exp (-δ)^N :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ1) (Real.one_sub_le_exp_neg δ) _
  have hsmall : (1-δ)^N*(rectangles H n).card<1 := by
    calc
      _ ≤ Real.exp (-δ)^N*(H.card : ℝ)^n :=
        mul_le_mul hpow hcard (by positivity) (by positivity)
      _ = Real.exp ((n : ℝ)*Real.log H.card-(N : ℝ)*δ) := by
        have hE : (H.card : ℝ)^n=Real.exp ((n:ℝ)*Real.log H.card) := by
          rw [Real.exp_natCast_mul,Real.exp_log hHpos]
        rw [←Real.exp_natCast_mul,hE,←Real.exp_add]
        congr 1
        ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : Nonempty (Fin n→V) := by
    by_contra h
    have he : IsEmpty (Fin n→V) := not_nonempty_iff.mp h
    simp at hPsum
  obtain ⟨T,hT,hcover⟩ := greedy_cover_of_small (rectangles H n) P hP hPsum hδ1 hPside N hsmall
  exact ⟨T,hT,hcover⟩


omit [Fintype V] in
/-- The lower recurrence applied to a given transversal: each slice
over a side projects to a transversal of the previous tensor power. -/
theorem slice_hits {H : Finset (Finset V)} {n : ℕ}
    {T : Finset (Fin (n+1)→V)}
    (hT : ∀ R∈rectangles H (n+1),¬Disjoint T R) {S : Finset V} (hS : S∈H) :
    ∀ R∈rectangles H n,¬Disjoint ((T.filter (fun x=>x 0∈S)).image Fin.tail) R := by
  intro R hR
  obtain ⟨F,hF,rfl⟩ := mem_rectangles.mp hR
  have hG : rectangle (Fin.cons S F)∈rectangles H (n+1) := by
    apply mem_rectangles.mpr
    refine ⟨_,?_,rfl⟩
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · simpa using hS
    · simpa using hF i
  obtain ⟨x,hx,hR'⟩ := Finset.not_disjoint_iff.mp (hT _ hG)
  have hmem := Fintype.mem_piFinset.mp hR'
  refine Finset.not_disjoint_iff.mpr ⟨Fin.tail x,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by simpa using hmem 0⟩,rfl⟩
  · exact Fintype.mem_piFinset.mpr (fun j=>by simpa [Fin.tail] using hmem j.succ)

/-- The exponential lower bound uses only the defining minimization
property of the fractional transversal, applied to the actual slices. -/
theorem rectangle_lower (H : Finset (Finset V)) {ρ : ℝ} (hρ : 0<ρ)
    (hmin : ∀ w : V→ℝ, (∀ i,0≤w i) → (∀ S∈H,1≤∑ i∈S,w i) → ρ≤∑ i,w i)
    (n : ℕ) (T : Finset (Fin n→V)) (hT : ∀ R∈rectangles H n,¬Disjoint T R) :
    ρ^n≤(T.card : ℝ) := by
  classical
  induction n with
  | zero =>
    let F : Fin 0→Finset V := Fin.elim0
    have hR : rectangle F∈rectangles H 0 := mem_rectangles.mpr ⟨F,fun j=>Fin.elim0 j,rfl⟩
    obtain ⟨x,hx,_⟩ := Finset.not_disjoint_iff.mp (hT _ hR)
    have hp : 1≤T.card := Finset.card_pos.mpr ⟨x,hx⟩
    simpa using (show (1:ℝ)≤T.card by exact_mod_cast hp)
  | succ n ih =>
    let m : V→ℝ := fun i=>((T.filter (fun x=>x 0=i)).card : ℝ)
    have hsum (S : Finset V) : ∑ i∈S,m i=((T.filter (fun x=>x 0∈S)).card : ℝ) := by
      dsimp only [m]
      exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T S (fun x=>x 0)
    have hmass : ∑ i,m i=(T.card : ℝ) := by simpa using hsum Finset.univ
    have hside : ∀ S∈H,ρ^n≤∑ i∈S,m i := by
      intro S hS
      have hP := ih _ (slice_hits hT hS)
      have hc : (((T.filter (fun x=>x 0∈S)).image Fin.tail).card : ℝ)≤
          ((T.filter (fun x=>x 0∈S)).card : ℝ) := by exact_mod_cast Finset.card_image_le
      rw [hsum]
      exact hP.trans hc
    let w : V→ℝ := fun i=>m i/ρ^n
    have hp : 0<ρ^n := pow_pos hρ _
    have hw : ∀ i,0≤w i := fun i=>div_nonneg (by positivity) hp.le
    have hf : ∀ S∈H,1≤∑ i∈S,w i := by
      intro S hS
      simp only [w,div_eq_mul_inv,←Finset.sum_mul]
      rw [←div_eq_mul_inv]
      rw [le_div_iff₀ hp,one_mul]
      exact hside S hS
    have h := hmin w hw hf
    simp only [w,div_eq_mul_inv,←Finset.sum_mul,hmass] at h
    rw [←div_eq_mul_inv] at h
    rw [le_div_iff₀ hp] at h
    simpa [pow_succ,mul_comm] using h


open Filter
open scoped Topology in
/-- The ceiling and linear logarithmic factor have unit exponential
rate. All roots are the actual real reciprocal-power functions. -/
theorem root_squeeze {ρ L : ℝ} (hρ : 1≤ρ) (hL : 0≤L) (t : ℕ→ℕ)
    (hlo : ∀ n,1≤n→ρ^n≤(t n : ℝ))
    (hhi : ∀ n,1≤n→t n≤⌈ρ^n*(1+n*L)⌉₊) :
    Tendsto (fun n : ℕ=>(t n : ℝ)^((1:ℝ)/n)) atTop (𝓝 ρ) := by
  let C := 2+L
  have hC : 0<C := by dsimp [C]; linarith
  have hρ0 : 0≤ρ := by linarith
  have hbase : Tendsto (fun n : ℕ=>C*n) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop).const_mul_atTop hC
  have hroot : Tendsto (fun n : ℕ=>(C*n)^((1:ℝ)/n)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add 1 (1/C) 0 (by positivity : 0≠1/C)).comp hbase
    apply h.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply,add_zero]
    congr 1
    have hden : 1/C*(C*(n:ℝ))=(n:ℝ) := by field_simp
    rw [hden]
  have hupper : Tendsto (fun n : ℕ=>ρ*(C*n)^((1:ℝ)/n)) atTop (𝓝 ρ) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hexp : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
    have h := Real.rpow_le_rpow (pow_nonneg hρ0 _) (hlo n hn) (by positivity : 0≤1/(n:ℝ))
    rw [←Real.rpow_natCast,←Real.rpow_mul hρ0,hexp,Real.rpow_one] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have hp : 1≤ρ^n := one_le_pow₀ hρ
    have hf : 0≤ρ^n*(1+n*L) := by positivity
    have hceil : (t n:ℝ)≤ρ^n*(1+n*L)+1 :=
      (by exact_mod_cast hhi n hn : (t n:ℝ)≤(⌈ρ^n*(1+n*L)⌉₊:ℝ)).trans (Nat.ceil_lt_add_one hf).le
    have hbound : ρ^n*(1+n*L)+1≤ρ^n*(C*n) := by
      have ha : 1+(n:ℝ)*L+1≤C*n := by dsimp [C]; nlinarith
      calc
        _ ≤ ρ^n*(1+n*L)+ρ^n := by linarith
        _ = ρ^n*(1+n*L+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (pow_nonneg hρ0 _)
    have hexp : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
    have h := Real.rpow_le_rpow (by positivity : 0≤(t n:ℝ)) (hceil.trans hbound)
      (by positivity : 0≤1/(n:ℝ))
    rw [Real.mul_rpow (pow_nonneg hρ0 _) (by positivity),←Real.rpow_natCast,
      ←Real.rpow_mul hρ0,hexp,Real.rpow_one] at h
    exact h


/-- Complementing every side gives another rectangle disjoint from
the original whenever the number of coordinates is positive. -/
theorem rectangle_opposite {H : Finset (Finset V)} (hH : ∀ S∈H,Sᶜ∈H)
    {n : ℕ} (hn : 0<n) {R : Finset (Fin n→V)} (hR : R∈rectangles H n) :
    ∃ Q∈rectangles H n, Disjoint R Q := by
  obtain ⟨S,hS,rfl⟩ := mem_rectangles.mp hR
  let F := fun j=>(S j)ᶜ
  refine ⟨rectangle F,mem_rectangles.mpr ⟨F,fun j=>hH _ (hS j),rfl⟩,?_⟩
  rw [Finset.disjoint_left]
  intro x hx hQ
  have h1 := Fintype.mem_piFinset.mp hx ⟨0,hn⟩
  have h2 := Fintype.mem_piFinset.mp hQ ⟨0,hn⟩
  exact Finset.mem_compl.mp h2 h1

theorem cutSides_compl {r : ℕ} {A : CutFamily r} {S : Finset (Fin r)} (h : S∈cutSides A) :
    Sᶜ∈cutSides A := by
  obtain ⟨D,hD,hS⟩ := (cutSides_mem A S).mp h
  obtain ⟨P,_,_,he⟩ := D.property
  refine (cutSides_mem A _).mpr ⟨D,hD,?_⟩
  rw [he] at hS ⊢
  rcases Finset.mem_insert.mp hS with hS|hS
  · subst S; simp
  · have e := Finset.mem_singleton.mp hS
    subst S
    simp

theorem cutSides_ne_empty {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    (cutSides A).Nonempty := by
  obtain ⟨D,hD⟩ := hA
  obtain ⟨P,_,_,he⟩ := D.property
  exact ⟨P,(cutSides_mem A P).mpr ⟨D,hD,by rw [he];simp⟩⟩

/-- Reverse digits before Mathlib's little-endian radix bijection:
the first coordinate has the largest place value. -/
def tensorIndex (r n : ℕ) : (Fin n→Fin r) ≃ Fin (r^n) :=
  (⟨fun x j=>x j.rev,fun x j=>x j.rev,by intro x;funext j;simp,
      by intro x;funext j;simp⟩ : (Fin n→Fin r) ≃ (Fin n→Fin r)).trans finFunctionFinEquiv

def indexedSide {r n : ℕ} (R : Finset (Fin n→Fin r)) : Finset (Fin (r^n)) :=
  R.map (tensorIndex r n).toEmbedding

theorem indexedSide_mem {r n : ℕ} (R : Finset (Fin n→Fin r)) (x : Fin (r^n)) :
    x∈indexedSide R ↔ (tensorIndex r n).symm x∈R := by
  simp [indexedSide]

theorem indexedSide_nonempty {r n : ℕ} {R : Finset (Fin n→Fin r)}
    (hR : R.Nonempty) : (indexedSide R).Nonempty := hR.map

theorem indexedSide_complement_nonempty {r n : ℕ} {A : CutFamily r} (hn : 0<n)
    {R : Finset (Fin n→Fin r)} (hR : R∈rectangles (cutSides A) n) :
    (indexedSide R)ᶜ.Nonempty := by
  obtain ⟨Q,hQ,hd⟩ := rectangle_opposite (fun S hS=>cutSides_compl hS) hn hR
  obtain ⟨x,hx⟩ := rectangles_nonempty_edges (cutSides_nonempty_members A) n Q hQ
  refine ⟨tensorIndex r n x,Finset.mem_compl.mpr ?_⟩
  rw [indexedSide_mem,Equiv.symm_apply_apply]
  exact fun h=>Finset.disjoint_left.mp hd h hx

/-- An attached rectangular side is nonempty. This is the explicit
proof field used in the literal tensor cut. -/
theorem tensorCuts_side_nonempty {r : ℕ} (A : CutFamily r) (n : ℕ)
    (R : ↥(rectangles (cutSides A) n)) :
    (indexedSide R.val).Nonempty := by
  exact indexedSide_nonempty
    (rectangles_nonempty_edges (cutSides_nonempty_members A) n _ R.property)

def tensorCuts {r : ℕ} (A : CutFamily r) (n : ℕ) (hn : 0<n) : CutFamily (r^n) :=
  (rectangles (cutSides A) n).attach.image (fun R=>
    coordinateCutOfSide (indexedSide R.val)
      (tensorCuts_side_nonempty A n R)
      (indexedSide_complement_nonempty hn R.property))

theorem tensorCuts_cut_iff {r n : ℕ} {A : CutFamily r} (hn : 0<n)
    {D : CoordinateCut (r^n)} :
    D∈tensorCuts A n hn ↔ ∃ R∈rectangles (cutSides A) n,
      D.val={indexedSide R,(indexedSide R)ᶜ} := by
  constructor
  · intro hD
    obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hD
    exact ⟨R.val,R.property,rfl⟩
  · rintro ⟨R,hR,hD⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨R,hR⟩,Finset.mem_attach _ _,?_⟩
    exact Subtype.ext hD.symm

theorem tensorSides_iff {r n : ℕ} {A : CutFamily r} (hn : 0<n)
    {S : Finset (Fin (r^n))} :
    S∈cutSides (tensorCuts A n hn) ↔ ∃ R∈rectangles (cutSides A) n,
      S=indexedSide R ∨ S=(indexedSide R)ᶜ := by
  constructor
  · intro hS
    obtain ⟨D,hD,hSD⟩ := (cutSides_mem _ _).mp hS
    obtain ⟨R,hR,he⟩ := (tensorCuts_cut_iff hn).mp hD
    rw [he] at hSD
    exact ⟨R,hR,by simpa only [Finset.mem_insert,Finset.mem_singleton] using hSD⟩
  · rintro ⟨R,hR,he⟩
    let D := coordinateCutOfSide (indexedSide R)
      (indexedSide_nonempty (rectangles_nonempty_edges (cutSides_nonempty_members A) n _ hR))
      (indexedSide_complement_nonempty hn hR)
    apply (cutSides_mem _ _).mpr
    refine ⟨D,(tensorCuts_cut_iff hn).mpr ⟨R,hR,rfl⟩,?_⟩
    change S∈{indexedSide R,(indexedSide R)ᶜ}
    simpa only [Finset.mem_insert,Finset.mem_singleton] using he


def tensorMap {r s n : ℕ} (phi : Fin s→Fin r) : Fin (s^n)→Fin (r^n) :=
  fun x=>tensorIndex r n (fun j=>phi ((tensorIndex s n).symm x j))

theorem preimage_rectangular {r s n : ℕ} (phi : Fin s→Fin r)
    (F : Fin n→Finset (Fin r)) :
    coordinatePreimage (tensorMap phi) (indexedSide (rectangle F)) =
      indexedSide (rectangle (fun j=>coordinatePreimage phi (F j))) := by
  ext x
  simp only [coordinatePreimage,Finset.mem_filter,Finset.mem_univ,true_and,
    indexedSide_mem,tensorMap,Equiv.symm_apply_apply,rectangle,Fintype.mem_piFinset]

theorem cutSides_preimage {r s : ℕ} {A : CutFamily r} {B : CutFamily s}
    {phi : Fin s→Fin r} (hphi : CutAdmissible A B phi)
    {S : Finset (Fin r)} (hS : S∈cutSides A) :
    coordinatePreimage phi S∈cutSides B := by
  obtain ⟨D,hD,hS'⟩ := (cutSides_mem A S).mp hS
  obtain ⟨E,hE,hPull⟩ := hphi D hD
  apply (cutSides_mem B _).mpr
  exact ⟨E,hE,by rw [hPull,coordinateCutPullback];exact Finset.mem_image.mpr ⟨S,hS',rfl⟩⟩

theorem tensor_admissible {r s n : ℕ} {A : CutFamily r} {B : CutFamily s}
    {phi : Fin s→Fin r} (hphi : CutAdmissible A B phi) (hn : 0<n) :
    CutAdmissible (tensorCuts A n hn) (tensorCuts B n hn) (tensorMap phi) := by
  intro D hD
  obtain ⟨R,hR,hEq⟩ := (tensorCuts_cut_iff hn).mp hD
  obtain ⟨F,hF,rfl⟩ := mem_rectangles.mp hR
  let R' := rectangle (fun j=>coordinatePreimage phi (F j))
  have hR' : R'∈rectangles (cutSides B) n :=
    mem_rectangles.mpr ⟨_,fun j=>cutSides_preimage hphi (hF j),rfl⟩
  let E := coordinateCutOfSide (indexedSide R')
    (indexedSide_nonempty (rectangles_nonempty_edges (cutSides_nonempty_members B) n _ hR'))
    (indexedSide_complement_nonempty hn hR')
  refine ⟨E,(tensorCuts_cut_iff hn).mpr ⟨R',hR',rfl⟩,?_⟩
  change {indexedSide R',(indexedSide R')ᶜ}=coordinateCutPullback (tensorMap phi) D
  rw [coordinateCutPullback,hEq,Finset.image_insert,Finset.image_singleton,
    coordinatePreimage_compl,preimage_rectangular]

theorem tensor_class_inclusion {r s n : ℕ} (hr : 1≤r) {A : CutFamily r} {B : CutFamily s}
    (hn : 0<n) (h : ∀ (X : Type u) (G : SimpleGraph X),InCutClass G A→InCutClass G B) :
    ∀ (X : Type u) (G : SimpleGraph X),InCutClass G (tensorCuts A n hn)→InCutClass G (tensorCuts B n hn) := by
  obtain ⟨phi,hphi⟩ := (cutClassInclusion_iff_admissible hr).mp h
  have hp : 1≤r^n := Nat.one_le_pow _ _ hr
  exact (cutClassInclusion_iff_admissible hp).mpr ⟨tensorMap phi,tensor_admissible hphi hn⟩


theorem tau_one_le_transversal (H : Finset (Finset V)) (T : Finset V)
    (hT : ∀ S∈H,¬Disjoint T S) : tau_b H 1≤T.card := by
  classical
  let m : V→ℕ := fun i=>if i∈T then 1 else 0
  have hm : IntegralCover H 1 m := by
    intro S hS
    obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp (hT S hS)
    have e : m i=1 := ite_eq_left hi
    exact e.symm ▸ Finset.single_le_sum (fun _ _=>Nat.zero_le _) hj
  have hs : ∑ i,m i=T.card := by
    simp only [m,←Finset.sum_filter]
    simp
  exact hs ▸ tau_b_le hm

theorem tau_one_transversal (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    ∃ T : Finset V, T.card=tau_b H 1 ∧ ∀ S∈H,¬Disjoint T S := by
  classical
  obtain ⟨m,hm,he⟩ := tau_b_attained H 1 hH
  let T := Finset.univ.filter (fun i=>0<m i)
  have hhit : ∀ S∈H,¬Disjoint T S := by
    intro S hS hdis
    have hzero : ∑ i∈S,m i=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hn
      have hmem : i∈T := by simp [T, Nat.pos_of_ne_zero hn]
      exact Finset.disjoint_left.mp hdis hmem hi
    have := hm S hS
    omega
  have hcard : T.card≤∑ i,m i := by
    calc
      _ = ∑ i : V,if 0<m i then 1 else 0 := by
        simp only [T,Finset.card_eq_sum_ones,Finset.sum_filter]
      _ ≤ _ := Finset.sum_le_sum (fun i _=>by split <;> omega)
  exact ⟨T,le_antisymm (he ▸ hcard) (tau_one_le_transversal H T hhit),hhit⟩

theorem indexed_hits_iff {r n : ℕ} (T R : Finset (Fin n→Fin r)) :
    (¬Disjoint (indexedSide T) (indexedSide R)) ↔ ¬Disjoint T R := by
  rw [Finset.not_disjoint_iff,Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨(tensorIndex r n).symm x,(indexedSide_mem T x).mp hx,(indexedSide_mem R x).mp hy⟩
  · rintro ⟨x,hx,hy⟩
    refine ⟨tensorIndex r n x,?_ ,?_⟩ <;> rw [indexedSide_mem,Equiv.symm_apply_apply] <;> assumption

theorem tensor_transversal_iff {r n : ℕ} {A : CutFamily r} (hn : 0<n)
    (T : Finset (Fin n→Fin r)) :
    (∀ S∈cutSides (tensorCuts A n hn),¬Disjoint (indexedSide T) S) ↔
    (∀ R∈rectangles (cutSides A) n,¬Disjoint T R) := by
  constructor
  · intro h R hR
    exact (indexed_hits_iff T R).mp (h _ ((tensorSides_iff hn).mpr ⟨R,hR,Or.inl rfl⟩))
  · intro h S hS
    obtain ⟨R,hR,he⟩ := (tensorSides_iff hn).mp hS
    rcases he with rfl|rfl
    · exact (indexed_hits_iff T R).mpr (h R hR)
    · obtain ⟨Q,hQ,hd⟩ := rectangle_opposite (fun S hS=>cutSides_compl hS) hn hR
      obtain ⟨x,hx,hxQ⟩ := Finset.not_disjoint_iff.mp (h Q hQ)
      refine Finset.not_disjoint_iff.mpr ⟨tensorIndex r n x,?_ ,?_⟩
      · rw [indexedSide_mem,Equiv.symm_apply_apply]; exact hx
      · rw [Finset.mem_compl,indexedSide_mem,Equiv.symm_apply_apply]
        exact fun hxR=>Finset.disjoint_left.mp hd hxR hxQ

/-- Exact tau_b at b=1 is attained by a rectangle transversal, and
any such transversal supplies a legitimate integral cover of both
sides of the tensor cut family. -/
theorem tensor_tau_attained {r n : ℕ} (A : CutFamily r) (hn : 0<n) :
    ∃ T : Finset (Fin n→Fin r),T.card=tau_b (cutSides (tensorCuts A n hn)) 1 ∧
      ∀ R∈rectangles (cutSides A) n,¬Disjoint T R := by
  obtain ⟨P,hP,hh⟩ := tau_one_transversal (cutSides (tensorCuts A n hn))
    (cutSides_nonempty_members _)
  let T := P.map (tensorIndex r n).symm.toEmbedding
  have he : indexedSide T=P := by
    ext x
    rw [indexedSide_mem]
    simp [T]
  refine ⟨T,by simpa [T] using hP,(tensor_transversal_iff hn T).mp ?_⟩
  rwa [he]

theorem tensor_tau_le {r n : ℕ} (A : CutFamily r) (hn : 0<n)
    (T : Finset (Fin n→Fin r)) (hT : ∀ R∈rectangles (cutSides A) n,¬Disjoint T R) :
    tau_b (cutSides (tensorCuts A n hn)) 1≤T.card := by
  have h := tau_one_le_transversal (cutSides (tensorCuts A n hn)) (indexedSide T)
    ((tensor_transversal_iff hn T).mpr hT)
  simpa [indexedSide] using h


omit [DecidableEq V] in
theorem tauStar_ge_one (H : Finset (Finset V)) (hH : H.Nonempty)
    (hne : ∀ S∈H,S.Nonempty) : 1≤tauStar H := by
  obtain ⟨w,hw,_,he⟩ := tauStar_attained H hne
  obtain ⟨S,hS⟩ := hH
  rw [←he]
  exact (hw.2 S hS).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _=>hw.1 i))

/-- The two exact bounds of the manuscript for the actual tensor cut
family, including the natural ceiling and actual fractional optimum. -/
theorem tensor_rate_bounds {r n : ℕ} (A : CutFamily r) (hA : A.Nonempty) (hn : 0<n) :
    (tauStar (cutSides A))^n≤(tau_b (cutSides (tensorCuts A n hn)) 1 : ℝ) ∧
      tau_b (cutSides (tensorCuts A n hn)) 1≤
        ⌈(tauStar (cutSides A))^n*(1+n*Real.log (cutSides A).card)⌉₊ := by
  let H := cutSides A
  let ρ := tauStar H
  have hH : H.Nonempty := cutSides_ne_empty hA
  have hne : ∀ S∈H,S.Nonempty := cutSides_nonempty_members A
  have hρ : 1≤ρ := tauStar_ge_one H hH hne
  have hp : 0<ρ := by linarith
  obtain ⟨T,hT,hHit⟩ := tensor_tau_attained A hn
  have hl := rectangle_lower H hp (fun w h0 hf=>tauStar_le (show FractionalCover H w from ⟨h0,hf⟩)) n T hHit
  rw [hT] at hl
  refine ⟨hl,?_⟩
  obtain ⟨w,hw,_,he⟩ := tauStar_attained H hne
  let p : Fin r→ℝ := fun i=>w i/ρ
  have h0 : ∀ i,0≤p i := fun i=>div_nonneg (hw.1 i) hp.le
  have hsum : ∑ i,p i=1 := by
    simp only [p,div_eq_mul_inv,←Finset.sum_mul,he]
    change ρ*ρ⁻¹=1
    exact mul_inv_cancel₀ hp.ne'
  have hside : ∀ S∈H,1/ρ≤∑ i∈S,p i := by
    intro S hS
    simp only [p,div_eq_mul_inv,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw.2 S hS) (inv_nonneg.mpr hp.le)
  obtain ⟨U,hU,hHitU⟩ := rectangle_upper H hH p h0 hsum hρ hside n
  exact (tensor_tau_le A hn U hHitU).trans hU

noncomputable def tensorDimension {r : ℕ} (A : CutFamily r) (n : ℕ) : ℕ :=
  if hn : 0<n then tau_b (cutSides (tensorCuts A n hn)) 1 else 1

theorem tensorDimension_eq {r n : ℕ} (A : CutFamily r) (hn : 0<n) :
    tensorDimension A n=tau_b (cutSides (tensorCuts A n hn)) 1 := by
  simp [tensorDimension,hn]

theorem tensorGraph_D_one {r n : ℕ} (A : CutFamily r) (hr : 1≤r) (hn : 0<n) :
    D_b (separatedCutGraph (X:=ℕ) (Nat.one_le_pow n r hr) (tensorCuts A n hn)) 1=
      (tensorDimension A n : ℕ∞) := by
  rw [tensorDimension_eq A hn,separatedCutGraph_D_b]

open scoped Topology in
theorem tensor_rate_limit {r : ℕ} (A : CutFamily r) (hA : A.Nonempty) :
    Tendsto (fun n : ℕ=>(tensorDimension A n : ℝ)^((1:ℝ)/n)) atTop
      (𝓝 (tauStar (cutSides A))) := by
  have hH := cutSides_ne_empty hA
  have hc : (1:ℝ)≤(cutSides A).card := by exact_mod_cast hH.card_pos
  apply root_squeeze (tauStar_ge_one _ hH (cutSides_nonempty_members A))
    (Real.log_nonneg hc) (tensorDimension A)
  · intro n hn
    rw [tensorDimension_eq A hn]
    exact (tensor_rate_bounds A hA hn).1
  · intro n hn
    rw [tensorDimension_eq A hn]
    exact (tensor_rate_bounds A hA hn).2


theorem tensorIndex_radix {r n : ℕ} (x : Fin n→Fin r) :
    (tensorIndex r n x).val=∑ j : Fin n,(x j.rev).val*r^j.val := by
  exact finFunctionFinEquiv_apply (fun j=>x j.rev)

theorem tensorIndex_one {r : ℕ} (x : Fin 1→Fin r) :
    (tensorIndex r 1 x).val=(x 0).val := by
  rw [tensorIndex_radix]
  simp

theorem tensorOne_preimage {r : ℕ} (S : Finset (Fin r)) :
    indexedSide (rectangle (fun _ : Fin 1=>S))=
      coordinatePreimage (fun x : Fin (r^1)=>Fin.cast (pow_one r) x) S := by
  ext x
  simp only [indexedSide_mem,rectangle,Fintype.mem_piFinset,Fin.forall_fin_one,
    coordinatePreimage,Finset.mem_filter,Finset.mem_univ,true_and]
  have he : (tensorIndex r 1).symm x 0=Fin.cast (pow_one r) x := by
    apply Fin.ext
    change ((tensorIndex r 1).symm x 0).val=x.val
    simpa only [Equiv.apply_symm_apply] using (tensorIndex_one ((tensorIndex r 1).symm x)).symm
  rw [he]

theorem tensor_one_exact {r : ℕ} (A : CutFamily r) (hn : 0<1) :
    ∀ D : CoordinateCut (r^1),D∈tensorCuts A 1 hn ↔
      ∃ E∈A,D.val=coordinateCutPullback (fun x : Fin (r^1)=>Fin.cast (pow_one r) x) E := by
  intro D
  rw [tensorCuts_cut_iff hn]
  constructor
  · rintro ⟨R,hR,he⟩
    obtain ⟨S,hS,rfl⟩ := mem_rectangles.mp hR
    have e : S=fun _=>S 0 := by funext i; have hi : i=0 := Subsingleton.elim _ _; rw [hi]
    rw [e,tensorOne_preimage] at he
    obtain ⟨E,hE,hSE⟩ := (cutSides_mem A _).mp (hS 0)
    obtain ⟨P,hP,hPc,hEP⟩ := E.property
    refine ⟨E,hE,?_⟩
    rw [coordinateCutPullback,hEP,Finset.image_insert,Finset.image_singleton,coordinatePreimage_compl]
    rw [hEP] at hSE
    rcases Finset.mem_insert.mp hSE with h|h
    · simpa [h] using he
    · have h' := Finset.mem_singleton.mp h
      rw [h',coordinatePreimage_compl,compl_compl,Finset.pair_comm] at he
      exact he
  · rintro ⟨E,hE,he⟩
    obtain ⟨P,hP,hPc,hEP⟩ := E.property
    have hS : P∈cutSides A := (cutSides_mem A P).mpr ⟨E,hE,by rw [hEP];simp⟩
    refine ⟨rectangle (fun _=>P),mem_rectangles.mpr ⟨_,fun _=>hS,rfl⟩,?_⟩
    rw [tensorOne_preimage]
    rw [coordinateCutPullback,hEP,Finset.image_insert,Finset.image_singleton,coordinatePreimage_compl] at he
    exact he


open scoped Topology in
/-- The second limit uses the actual repeated-comparison dimension of
the original cut graph (the first tensor power up to its numbering). -/
theorem original_dimension_ratio_limit {r : ℕ} (hr : 1≤r) (A : CutFamily r) :
    Tendsto (fun b : ℕ=>((D_b (separatedCutGraph (X:=ℕ) hr A) b).toNat : ℝ)/(b:ℝ))
      atTop (𝓝 (tauStar (cutSides A))) := by
  simpa only [separatedCutGraph_D_b,ENat.toNat_natCast] using
    tau_b_div_tendsto (cutSides A) (cutSides_nonempty_members A)

open scoped Topology in
theorem tensor_two_limits {r : ℕ} (hr : 1≤r) (A : CutFamily r) (hA : A.Nonempty) :
    Tendsto (fun n : ℕ=>(tensorDimension A n : ℝ)^((1:ℝ)/n)) atTop (𝓝 (tauStar (cutSides A))) ∧
    Tendsto (fun b : ℕ=>((D_b (separatedCutGraph (X:=ℕ) hr A) b).toNat : ℝ)/(b:ℝ))
      atTop (𝓝 (tauStar (cutSides A))) :=
  ⟨tensor_rate_limit A hA,original_dimension_ratio_limit hr A⟩


omit [Fintype V] in
/-- The rectangle indicator is exactly the corresponding tensor
incidence matrix row: no arbitrary subset is added. -/
theorem rectangle_incidence {n : ℕ} (S : Fin n→Finset V) (x : Fin n→V) :
    (if x∈rectangle S then (1:ℕ) else 0)=∏ j,if x j∈S j then 1 else 0 := by
  by_cases h : ∀ j,x j∈S j
  · have hmem : x∈rectangle S := Fintype.mem_piFinset.mpr h
    simp [hmem,h]
  · have hmem : x∉rectangle S := fun hm=>h (Fintype.mem_piFinset.mp hm)
    push Not at h
    obtain ⟨j,hj⟩ := h
    rw [ite_eq_right hmem]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end TensorCovering
end OrdinalGraphEmbeddings
