module

public import UniqueSums.Cluster
public import UniqueSums.Counts

@[expose] public section

/-! # Theorem 1: all relative intervals, the same set and its double.
The lower-count witness works at every sufficiently large real x, not just
a subsequence of dyadic endpoints. -/

namespace UniqueSums

theorem prefCount_mono (A : Set ℕ) {x y : ℝ} (h : x ≤ y) : prefCount A x ≤ prefCount A y := by
  unfold prefCount; exact_mod_cast Finset.card_le_card (show prefFin A x ⊆ prefFin A y by
    intro n hn; obtain ⟨hn,hl⟩ := mem_prefix.mp hn; exact mem_prefix.mpr ⟨hn,hl.trans h⟩)

theorem explicit_lower_local (c : ℝ) (hc : 0 < c) : LowerLocal explicitA c := by
  let b := min c 1
  have hb : 0 < b := lt_min hc (by norm_num)
  have hbc : b ≤ c := min_le_left ..
  obtain ⟨l,hl,X,hplace⟩ := cluster_placement hb (min_le_right c 1)
  let e := b*l/8
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨Real.sqrt e/2, by positivity, max X (1/e), ?_⟩
  intro x hx
  have hx' : 1/e ≤ x := (le_max_right ..).trans hx
  have hex : 1 ≤ e*x := by have := (div_le_iff₀ he).mp hx'; linarith
  have hxp : 0 < x := lt_of_lt_of_le (by positivity : 0 < 1/e) hx'
  obtain ⟨j,p,hlp,hf⟩ := hplace x ((le_max_left ..).trans hx)
  have hrad : e*x ≤ b*(4:ℝ)^p/8 := by dsimp [e]; nlinarith [mul_le_mul_of_nonneg_left hlp hb.le]
  obtain ⟨T,hT,hm⟩ := many_lower_choices hex
  have hxy : x ≤ (1+c)*x := by nlinarith [mul_nonneg hc.le hxp.le]
  have hbcx : (1+b)*x ≤ (1+c)*x := mul_le_mul_of_nonneg_right (by linarith) hxp.le
  have hfun : Function.Injective (fun u => piece j (4^p+u)) := by
    intro u v heq
    dsimp [piece] at heq
    have hh0 : 0 < 4^j := by positivity
    have hh1 : 0 < 4*(2*j+1) := by positivity
    have hh := Nat.eq_of_mul_eq_mul_left hh0 heq
    have hh' := Nat.add_left_cancel hh
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hh1 hh')
  have hmap := lower_count_of_embedding hxy (T := T) _ hfun (by
    intro u hu
    obtain ⟨huC,hux⟩ := hm u hu
    obtain ⟨ha,h1,h2⟩ := hf u huC (hux.trans hrad)
    exact ⟨ha,h1,h2.trans hbcx⟩)
  rw [Real.sqrt_mul he.le x] at hT
  nlinarith

theorem lower_local_double {A : Set ℕ} {c : ℝ} (h : LowerLocal A c) : LowerLocal (doubleSet A) c := by
  obtain ⟨d,hd,X,hX⟩ := h
  refine ⟨d/Real.sqrt 2, by positivity, max 0 (2*X),?_⟩
  intro x hx
  have hx0 := (le_max_left ..).trans hx
  have hx1 := (le_max_right ..).trans hx
  have hy := hX (x/2) (by linarith)
  rw [double_count,double_count,show (1+c)*x/2=(1+c)*(x/2) by ring]
  rw [Real.sqrt_div hx0] at hy
  calc d / Real.sqrt 2 * Real.sqrt x = d*(Real.sqrt x / Real.sqrt 2) := by ring
       _ ≤ _ := hy

private theorem lower_global {A : Set ℕ} (h : LowerLocal A 1) :
    ∃ d > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X, d*Real.sqrt x ≤ prefCount A x := by
  obtain ⟨d,hd,X,hX⟩ := h
  refine ⟨d/Real.sqrt 2,by positivity,max 0 (2*X),?_⟩
  intro x hx
  have hx0 := (le_max_left ..).trans hx
  have hx1 := (le_max_right ..).trans hx
  have hxx := hX (x/2) (by linarith)
  rw [show (1+(1:ℝ))*(x/2)=x by ring, Real.sqrt_div hx0] at hxx
  have hcount : 0 ≤ prefCount A (x/2) := Nat.cast_nonneg _
  calc d / Real.sqrt 2 * Real.sqrt x = d*(Real.sqrt x / Real.sqrt 2) := by ring
       _ ≤ prefCount A x := by linarith

private theorem upper_by_other {f g : ℝ} {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d)
    (hf : 0 ≤ f) (hg : d*Real.sqrt x ≤ g) (hprod : f*g ≤ 2*x+1) :
    f ≤ (3/d)*Real.sqrt x := by
  have hpos : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hr := Real.sq_sqrt (by linarith : 0 ≤ x)
  apply (le_of_mul_le_mul_right _ (mul_pos hd hpos))
  calc f*(d*Real.sqrt x) ≤ f*g := mul_le_mul_of_nonneg_left hg hf
    _ ≤ 3*x := by linarith
    _ = (3/d*Real.sqrt x)*(d*Real.sqrt x) := by field_simp; nlinarith

theorem explicit_sqrt_orders : SqrtOrder explicitA ∧ SqrtOrder (doubleSet explicitA) := by
  have h := explicit_lower_local 1 (by norm_num)
  obtain ⟨a,ha,X,hX⟩ := lower_global h
  obtain ⟨b,hb,Y,hY⟩ := lower_global (lower_local_double h)
  let Z := max 1 (max X Y)
  have bounds (x) (hx : Z ≤ x) :
      a*Real.sqrt x ≤ prefCount explicitA x ∧ b*Real.sqrt x ≤ prefCount (doubleSet explicitA) x ∧
      prefCount explicitA x ≤ (3/b)*Real.sqrt x ∧
      prefCount (doubleSet explicitA) x ≤ (3/a)*Real.sqrt x := by
    have h1 : 1 ≤ x := (le_max_left ..).trans hx
    have h2 := hX x ((le_max_left X Y).trans ((le_max_right ..).trans hx))
    have h3 := hY x ((le_max_right X Y).trans ((le_max_right ..).trans hx))
    have h4 := explicit_product_upper (show 0 ≤ x by linarith)
    exact ⟨h2,h3,upper_by_other h1 hb (Nat.cast_nonneg _) h3 h4,
      upper_by_other h1 ha (Nat.cast_nonneg _) h2 (by rwa [mul_comm])⟩
  exact ⟨⟨a,ha,3/b,by positivity,Z,fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.2.1⟩⟩,
    ⟨b,hb,3/a,by positivity,Z,fun x hx => ⟨(bounds x hx).2.1,(bounds x hx).2.2.2⟩⟩⟩

/-- Full Theorem 1, retaining a common threshold and a common constant for both sets. -/
theorem explicit_local_density :
    explicitA.Infinite ∧ (∀ n ∈ explicitA, 0 < n) ∧
    Function.Injective (fun z : explicitA × doubleSet explicitA => z.1.val+z.2.val) ∧
    (∀ (c : ℝ), 0 < c → ∃ η > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
      η*Real.sqrt x ≤ min (prefCount explicitA ((1+c)*x)-prefCount explicitA x)
        (prefCount (doubleSet explicitA) ((1+c)*x)-prefCount (doubleSet explicitA) x)) ∧
    SqrtOrder explicitA ∧ SqrtOrder (doubleSet explicitA) := by
  refine ⟨?_,?_,?_,?_,explicit_sqrt_orders⟩
  · apply (Set.infinite_range_of_injective (pow_right_strictMono₀ (by decide : 1 < (4:ℕ))).injective).mono
    rintro _ ⟨j,rfl⟩
    exact ⟨j,0,fun k _ => by simp, by simp [piece]⟩
  · rintro n ⟨j,u,_,rfl⟩; unfold piece; positivity
  · rintro ⟨a,b⟩ ⟨u,v⟩ he
    obtain ⟨i,hi,hei⟩ := b.2
    obtain ⟨j,hj,hej⟩ := v.2
    have hh : a.val+2*i = u.val+2*j := by simpa only [hei,hej] using he
    have hp : (a,(⟨i,hi⟩:explicitA)) = (u,(⟨j,hj⟩:explicitA)) := explicit_double_injective hh
    have ha := congrArg Prod.fst hp; have hb := congrArg Prod.snd hp
    have hij : i=j := congrArg Subtype.val hb
    exact Prod.ext ha (Subtype.ext (by change b.val=v.val; rw [← hei, ← hej,hij]))
  · intro c hc
    obtain ⟨a,ha,X,hX⟩ := explicit_lower_local c hc
    obtain ⟨b,hb,Y,hY⟩ := lower_local_double (explicit_lower_local c hc)
    refine ⟨min a b,lt_min ha hb,max X Y,?_⟩
    intro x hx; apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg x)).trans
        (hX x ((le_max_left ..).trans hx))
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg x)).trans
        (hY x ((le_max_right ..).trans hx))

end UniqueSums
