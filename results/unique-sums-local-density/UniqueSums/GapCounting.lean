module

public import UniqueSums.GapUpper

@[expose] public section

/-! # Counting points from an assumed upper bound on consecutive gaps
A maximal predecessor and the first subsequent point give a witness in each of a
family of disjoint integer subintervals. No regularity of short gaps is assumed. -/
namespace UniqueSums
open scoped BigOperators Classical

def GapLittle (A : Set ℕ) (α : ℝ) : Prop :=
  ∀ ε>(0:ℝ),∃ a₀ : ℕ,∀ a b : ℕ,a₀≤a → Consecutive A a b → (b-a:ℕ)≤ε*gapScale α a

theorem regular_unbounded {r : ℕ} {A : Fin r→Set ℕ} {α : Fin r→ℝ}
    (H : Regular A α) (i : Fin r) (T : ℕ) : ∃ a∈A i,T≤a := by
  classical
  obtain ⟨c,hc,_,_,X,hh⟩:=H i
  let x:=max 1 (max (T:ℝ) X)
  have hX : X≤x := (le_max_right ..).trans (le_max_right ..)
  have hT : (T:ℝ)≤x := (le_max_left ..).trans (le_max_right ..)
  have hx : 0<x := zero_lt_one.trans_le (le_max_left ..)
  have hpos := (mul_pos hc (Real.rpow_pos_of_pos hx (α i))).trans_le (hh x hX).1
  change 0<((regWindow (A i) x).card:ℝ) at hpos
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (by exact_mod_cast hpos : 0<(regWindow (A i) x).card)
  obtain ⟨hA,hL,_⟩:=(Finset.mem_filter.mp hv).2
  exact ⟨v,hA,by exact_mod_cast (hT.trans hL)⟩

theorem neighbor_at_cut {A : Set ℕ} (hu : ∀ T : ℕ, ∃ a∈A,T≤a) {T u : ℕ}
    (hT : ∃ a∈A,T≤a ∧ a<u) :
    ∃ a b, T≤a ∧ a<u ∧ u≤b ∧ Consecutive A a b := by
  classical
  let F:=(Finset.range u).filter (·∈A)
  obtain ⟨a₀,hA₀,ha₀,hu₀⟩:=hT
  have h₀ : a₀∈F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀,hA₀⟩
  let a:=F.max' ⟨_,h₀⟩
  have ha : a∈F := F.max'_mem _
  obtain ⟨hlu,hA⟩:=Finset.mem_filter.mp ha
  have hau := Finset.mem_range.mp hlu
  have hex : ∃ b, u≤b ∧ b∈A := by obtain ⟨v,hv,h⟩:=hu u; exact ⟨v,h,hv⟩
  let b:=Nat.find hex
  obtain ⟨hub,hb⟩:=Nat.find_spec hex
  refine ⟨a,b,ha₀.trans (F.le_max' a₀ h₀),hau,hub,hA,hb,hau.trans_le hub,?_⟩
  intro v hv hav
  apply Nat.find_min' hex
  refine ⟨?_,hv⟩
  by_contra! H
  have H':v∈F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr H,hv⟩
  exact (F.le_max' v H').not_gt hav

theorem count_covered_blocks (A : Set ℕ) (L W d : ℕ) (hd : 0<d)
    (H : ∀ t,L≤t → t<L+W → ∃ x∈A,t≤x ∧ x<t+d) :
    W/d≤((Finset.Ico L (L+W)).filter (·∈A)).card := by
  classical
  have hex (i : Fin (W/d)) : ∃ x∈A,L+i.val*d≤x ∧ x<L+(i.val+1)*d := by
    have hmul := Nat.mul_le_mul_right d (show i.val+1≤W/d from i.isLt)
    have h := hmul.trans (Nat.div_mul_le_self W d)
    obtain ⟨x,hx,hx',hx''⟩:=H (L+i.val*d) (by omega) (by rw [Nat.add_mul,one_mul] at h; omega)
    exact ⟨x,hx,hx',by rwa [Nat.add_mul,one_mul,←Nat.add_assoc]⟩
  choose f hf hl hh using hex
  have inside (i : Fin (W/d)) : f i∈(Finset.Ico L (L+W)).filter (·∈A) := by
    have h := (Nat.mul_le_mul_right d (show i.val+1≤W/d from i.isLt)).trans (Nat.div_mul_le_self W d)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Nat.le_add_right L _).trans (hl i),
      (hh i).trans_le (Nat.add_le_add_left h _)⟩,hf i⟩
  have strict (i j : Fin (W/d)) (hij : i.val<j.val) : f i<f j :=
    (hh i).trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right d hij) _).trans (hl j))
  have inj : Function.Injective f := by
    intro i j he; apply Fin.ext; by_contra! hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (strict i j h).ne he
    · exact (strict j i h).ne he.symm
  simpa using Finset.card_le_card_of_injOn f (fun i _ => inside i) inj.injOn (s:=Finset.univ)

theorem small_gap_cell_counts {A : Set ℕ} {α : ℝ} (hg : 0<1-α)
    (hu : ∀ T : ℕ, ∃ a∈A,T≤a) (H : GapLittle A α) {ε : ℝ} (he : 0<ε) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ h<n, ∀ j : ℕ,2^(n-h-1)≤j → j<2^(n-h) →
      (2:ℕ)^h / ⌈ε*n*(2:ℝ)^((1-α)*n)⌉₊ ≤ (dyadicCell A n (n-h) j).card := by
  let log2 := Real.log 2
  have hl : 0<log2 := Real.log_pos (by norm_num)
  obtain ⟨T,hh⟩:=H (ε/log2) (div_pos he hl)
  obtain ⟨a₀,ha₀,H₀⟩:=hu T
  obtain ⟨n₀,hn₀⟩:=pow_unbounded_of_one_lt a₀ (show (1:ℕ)<2 by decide)
  refine ⟨n₀+1,?_⟩; intro n hn h hhn j hj hj'
  let d:=⌈ε*n*(2:ℝ)^((1-α)*n)⌉₊
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : 0<d := Nat.ceil_pos.mpr (by positivity)
  rw [dyadicCell,Nat.sub_sub_self hhn.le,Nat.add_mul,one_mul]
  apply count_covered_blocks _ _ _ d hd
  intro t ht ht'
  have hlow : 2^(n-1)≤t := by
    have hh := Nat.mul_le_mul_right ((2:ℕ)^h) hj
    rw [←pow_add,show n-h-1+h=n-1 by omega] at hh; exact hh.trans ht
  have hhigh : t<(2:ℕ)^n := by
    have hh := Nat.mul_le_mul_right ((2:ℕ)^h) (show j+1≤2^(n-h) from hj')
    rw [←pow_add,Nat.sub_add_cancel hhn.le,Nat.add_mul,one_mul] at hh; exact ht'.trans_le hh
  have hal : a₀<t := hn₀.trans_le ((Nat.pow_le_pow_right (by decide) (show n₀≤n-1 by omega)).trans hlow)
  obtain ⟨a,b,ha,hat,htb,hab⟩:=neighbor_at_cut hu (T:=T) (u:=t) ⟨a₀,ha₀,H₀,hal⟩
  have hba := hh a b ha hab
  have hPa := Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast ((hat.trans hhigh).le) : (a:ℝ)≤(2:ℕ)^n) hg.le
  push_cast at hPa
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm (n:ℝ)] at hPa
  have hloga : Real.log a≤n*log2 := by
    by_cases h0 : a=0
    · subst a; simp; positivity
    · have hh' := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero h0) : 0<(a:ℝ))
        (by exact_mod_cast (hat.trans hhigh).le : (a:ℝ)≤(2:ℝ)^n)
      simpa [log2,Real.log_pow] using hh'
  have HL : 0≤n*log2 := by positivity
  have hprod := mul_le_mul hPa hloga (by
    rcases Nat.eq_zero_or_pos a with hh'|hh'; simp [hh']; exact Real.log_nonneg (by exact_mod_cast hh')) (Real.rpow_nonneg (by norm_num) _)
  have Hreal : ((b-a:ℕ):ℝ)≤ε*n*(2:ℝ)^((1-α)*n) := calc
    _ ≤ _ := hba
    _ ≤ (ε/log2)*((2:ℝ)^((1-α)*n)*(n*log2)) := mul_le_mul_of_nonneg_left hprod (div_nonneg he.le hl.le)
    _ = _ := by field_simp
  have hceil : b-a≤d := by exact_mod_cast Hreal.trans (Nat.le_ceil _)
  exact ⟨b,hab.2.1,htb,by omega⟩

end UniqueSums
