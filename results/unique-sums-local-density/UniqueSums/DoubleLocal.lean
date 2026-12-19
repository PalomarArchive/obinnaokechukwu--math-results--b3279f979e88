module

public import UniqueSums.DoubleEncoder
public import UniqueSums.GapUpper
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # One stream satisfying both sorts of local requirements
At admissible depths demand k⁻²+n⁻¹. Its two summands have bounded diagonal load.
The same stream therefore supplies a point in each gap-scale cell and square-root many
points in each fixed relative interval. -/
namespace UniqueSums
open scoped BigOperators Classical

noncomputable def plusDemand {r} {α : Fin r→ℝ} (u v : DemandArray r α) : DemandArray r α where
  demand i n k:=u.demand i n k+v.demand i n k
  nonneg i n k:=add_nonneg (u.nonneg ..) (v.nonneg ..)
  beyond i n k h:=by simp [u.beyond i n k h,v.beyond i n k h]
  mono i n k l hk hl:=add_le_add (u.mono i n k l hk hl) (v.mono i n k l hk hl)

theorem plus_budget {r} {α : Fin r→ℝ} {u v : DemandArray r α} (hu : BoundedBudget u) (hv : BoundedBudget v) :
    BoundedBudget (plusDemand u v) := by
  intro i; obtain ⟨U,hU⟩:=hu i; obtain ⟨V,hV⟩:=hv i
  exact ⟨U+V,fun h N => by simpa only [plusDemand,Finset.sum_add_distrib] using add_le_add (hU h N) (hV h N)⟩

noncomputable def squareProfile (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2
theorem square_pos (j) : 0<squareProfile j := by dsimp [squareProfile]; positivity
theorem square_antitone : Antitone squareProfile := by
  intro a b h; apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) _
theorem square_summable : Summable squareProfile := by
  have h := (summable_nat_add_iff 1 (f:=fun n:ℕ => 1/(n:ℝ)^2)).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  unfold squareProfile; simpa using h

noncomputable abbrev halfExp : Fin 2→ℝ := fun _=>1/2
noncomputable def doubledDemand : DemandArray 2 halfExp :=
  plusDemand (fixedDemand halfExp squareProfile square_antitone (fun j=>(square_pos j).le)) (gapDemand halfExp)

theorem doubled_budget : BoundedBudget doubledDemand :=
  plus_budget ((fixed_budget_iff (by decide) halfExp (by intro i; norm_num [halfExp]) _ _ _).mpr square_summable)
    (gap_budget (by intro i; norm_num [halfExp]) (by intro i; norm_num [halfExp]))

theorem doubled_local_from_schedule {c : ℝ} (hc : 0<c)
    (E : BitSchedule parityOwner 0 (target (augmented doubledDemand) c 0)) :
    (∀ t>(0:ℝ),LowerLocal E.outputs t) ∧ GapUpper E.outputs (1/2) := by
  let A:=E.outputs
  have H:=schedule_facts doubledDemand 0 parityOwner 1 (parity_balanced 0)
    (by norm_num [halfExp]) (by norm_num [halfExp]) hc E
  have cells (n k j : ℕ) (hn : 1≤n) (hk : 1≤k) (ha : k≤⌊(1/2:ℝ)*n⌋₊) (hj : j<2^k) :
      ⌊c*(2:ℝ)^((1/2:ℝ)*n-k)*(squareProfile (k-1)+1/(n:ℝ))⌋₊≤(dyadicCell A n k j).card := by
    have hkn : k≤n := by
      apply le_trans ha
      have h : (⌊(1/2:ℝ)*n⌋₊:ℝ)≤n := (Nat.floor_le (by positivity)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      exact_mod_cast h
    dsimp only [A]
    simpa only [target,doubledDemand,plusDemand,fixedDemand,gapDemand,halfExp,ite_eq_left ha] using H.2.2.2 n k j hk hkn hj
  constructor
  · intro t ht
    obtain ⟨b,hb,X,hX⟩:=relative_from_cells A (α:=1/2) squareProfile square_antitone square_pos hc
      (fun n k j hn hk ha _ hj=>le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)))
        (cells n k j hn hk ha hj)) (by norm_num) t ht
    exact ⟨b,hb,X,fun x h=>by simpa [Real.sqrt_eq_rpow] using hX x h⟩
  · obtain ⟨C,hC,n₀,H⟩:=reciprocal_filled_cells (A:=A) (α:=1/2) (by norm_num) (by norm_num) hc (by
      intro n k j hn hk ha _ hj
      apply le_trans _ (cells n k j hn hk ha hj)
      apply Nat.floor_mono
      simp only [div_eq_mul_inv,one_mul]
      apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (square_pos _).le) (by positivity))
    exact mesh_gap_upper (by norm_num) hC n₀ H

theorem double_gap {A : Set ℕ} (H : GapUpper A (1/2)) : GapUpper (doubleSet A) (1/2) := by
  obtain ⟨C,hC,a₀,h⟩:=H
  refine ⟨2*C,by positivity,2*(max 1 a₀),?_⟩
  intro u v hu H
  obtain ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hab,between⟩:=H
  change 2*(max 1 a₀)≤2*a at hu
  change 2*a<2*b at hab
  change ∀ x∈doubleSet A,2*a<x → 2*b≤x at between
  change (((2*b-2*a:ℕ):ℝ))≤2*C*gapScale (1/2) (2*a)
  have ha₀ : a₀≤a := by omega
  have ha1 : 1≤(a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have hab' : Consecutive A a b := ⟨ha,hb,by omega, fun x hx hax=>by
    have H:=between (2*x) ⟨x,hx,rfl⟩ (by omega); omega⟩
  have H':=h a b ha₀ hab'
  have hbnd : gapScale (1/2) a≤gapScale (1/2) (2*a) := by
    dsimp [gapScale]; push_cast
    have h₂ : (a:ℝ)≤2*a := by linarith
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) h₂ (by norm_num)) (Real.log_le_log (by linarith) h₂)
      (Real.log_nonneg ha1) (Real.rpow_nonneg (by positivity) _)
  have hsc : ((2*b-2*a:ℕ):ℝ)=2*((b-a:ℕ):ℝ) := by exact_mod_cast (show 2*b-2*a=2*(b-a) by omega)
  rw [hsc]; exact (mul_le_mul_of_nonneg_left H' (by norm_num)).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbnd (show 0≤2*C by positivity))

theorem sqrt_from_even {m} (E : BitSchedule parityOwner 0 m) (hl : LowerLocal E.outputs 1) :
    SqrtOrder E.outputs ∧ SqrtOrder (doubleSet E.outputs) := by
  obtain ⟨d,hd,X,hX⟩:=hl
  have low (x : ℝ) (hx : max 1 (2*X)≤x) : (d/Real.sqrt 2)*Real.sqrt x≤prefCount E.outputs x := by
    have hx0 : 0≤x := zero_le_one.trans ((le_max_left ..).trans hx)
    have hx' : X≤x/2 := by have := (le_max_right ..).trans hx; linarith
    have hh:=hX (x/2) hx'
    rw [show (1+(1:ℝ))*(x/2)=x by ring, Real.sqrt_div hx0] at hh
    have hz : 0≤prefCount E.outputs (x/2) := Nat.cast_nonneg _
    calc d/Real.sqrt 2*Real.sqrt x = d*(Real.sqrt x/Real.sqrt 2) := by ring
         _ ≤ _ := by linarith
  have upper (x : ℝ) (hx : 1≤x) : prefCount E.outputs x≤2*Real.sqrt x := by
    obtain ⟨q,hq,hq'⟩:=exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
    have hsub : prefFin E.outputs x ⊆ (Finset.range (2^(q+1))).filter (·∈E.outputs) := by
      intro a h; obtain ⟨hA,H⟩:=mem_prefix.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast H.trans_lt hq'),hA⟩
    have hn:=((Finset.card_le_card hsub).trans (E.bounded_output_count (q+1)))
    have hh:=Real.sqrt_le_sqrt hq
    have hp : ((freeCount parityOwner 0 (q+1)):ℝ)≤q/2+1 := by
      rw [(parity_count _).1]
      have he := Nat.div_mul_le_self (q+1+1) 2
      have he' : ((((q+1+1)/2:ℕ):ℝ))*2≤q+1+1 := by exact_mod_cast he
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) hp
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_one] at hr
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ))] at hh
    change ((prefFin E.outputs x).card:ℝ)≤_
    calc _ ≤ (2:ℝ)^(freeCount parityOwner 0 (q+1)) := by exact_mod_cast hn
         _ ≤ _ := hr.trans (by rw [mul_comm (2:ℝ)]; apply mul_le_mul_of_nonneg_right _ (by norm_num); convert hh using 2; ring)
  let Z:=max 1 (2*X)
  have orig : SqrtOrder E.outputs := ⟨d/Real.sqrt 2,by positivity,2,by norm_num,Z,
    fun x h => ⟨low x h,upper x ((le_max_left ..).trans h)⟩⟩
  obtain ⟨b,hb,B,hB,Y,hh⟩:=orig
  refine ⟨⟨b,hb,B,hB,Y,hh⟩,b/Real.sqrt 2,by positivity,B/Real.sqrt 2,by positivity,max 0 (2*Y),?_⟩
  intro x hx
  have hx' : Y≤x/2 := by have := (le_max_right ..).trans hx; linarith
  have hx0 : 0≤x := (le_max_left ..).trans hx
  obtain ⟨hlo,hhi⟩:=hh _ hx'
  rw [double_count,Real.sqrt_div hx0] at *
  rw [show b/Real.sqrt 2*Real.sqrt x=b*(Real.sqrt x/Real.sqrt 2) by ring,show B/Real.sqrt 2*Real.sqrt x=B*(Real.sqrt x/Real.sqrt 2) by ring]
  exact ⟨hlo,hhi⟩

end UniqueSums
