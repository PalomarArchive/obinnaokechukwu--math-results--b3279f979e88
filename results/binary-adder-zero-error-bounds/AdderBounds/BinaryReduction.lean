module

public import AdderBounds.BitPlans
public import AdderBounds.Capacity

@[expose] public section

/-! # Uniform upper bound by the tangent at a free interior point -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
def scaleFactor (d u : ℝ) := (1+line d u)*log 2
def intercept (d u : ℝ) := gain d u 0 - line d u*(log 2 + E u) + L d / 2
def cut (d u : ℝ) := (log (2+exp (L d)) - intercept d u)/scaleFactor d u
variable {d u : ℝ} {n : ℕ}
private theorem cross : ∀ a b c e : Letter, minus a b = minus c e → plus a e = plus c b := by
  decide

theorem flip_inj (P Q : Law (Word n Letter))
    (hi : InjOn (letterMap plus) (P.support Q)) : InjOn (letterMap minus) (P.support Q) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ h
  have he : letterMap plus (x,y') = letterMap plus (x',y) :=
    funext fun i => cross _ _ _ _ (congrFun h i)
  have e : (x,y') = (x',y) := @hi (x,y') ⟨hx,hy'⟩ (x',y) ⟨hx',hy⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem point (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) (P Q : Law Letter) :
    2*(scaleFactor d u*(P.entropy+Q.entropy) + intercept d u) ≤
      (top d (-d) P Q + top d d P Q)*log 2 := by
  have h := supporting hd hu (spin_mem P) (spin_mem Q)
  unfold gain at h
  rw [←bits P,←bits Q] at h
  have ht := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [top,top,add_mul,div_mul_cancel₀ _ ht,div_mul_cancel₀ _ ht,scaleFactor,intercept,gain]
  linarith only [h]

theorem partition (d : ℝ) : (∑ s : Fin 3, (2:ℝ)^weight d s) = 2+exp (L d) := by
  have ht := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he : (2:ℝ)^(L d/log 2) = exp (L d) := by
    rw [rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ ht]
  norm_num [Fin.sum_univ_succ,weight,he]
  ring

theorem average (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) (P Q : Law (Word n Letter))
    (hi : InjOn (letterMap plus) (P.support Q)) :
    scaleFactor d u*(P.entropy + Q.entropy) + n*intercept d u ≤ n*log (2+exp (L d)) := by
  have h₁ := P.local_bound Q plus (weight d) (top d (-d)) hi
    (fun U V => by obtain ⟨T,hT⟩ := (plus_max U V (abs_small hd)).1; exact ⟨T,hT.ge⟩)
  have h₂ := P.local_bound Q minus (weight d) (top d d) (flip_inj P Q hi)
    (fun U V => by obtain ⟨T,hT⟩ := (minus_max U V (abs_small hd)).1; exact ⟨T,hT.ge⟩)
  have hl (i : Fin n) := P.le (fun x => Q.le (fun y => point hd hu (P.front i x) (Q.back i y)))
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hl i
  simp only [Law.smul,Law.add,Law.mul,Law.const, ← Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hc := P.chain Q
  rw [Finset.sum_add_distrib] at hc
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have he := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ht.le
  rw [partition d] at he
  simp only [logb,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne'] at he
  rw [hc] at hs
  linarith only [hs,he]

theorem scale_pos (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : 0 < scaleFactor d u :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos (line_nonneg hd hu)) (log_pos (by norm_num))

theorem capacity_cut (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    capacity 2 ≤ cut d u := by
  apply upper_transfer
  intro n hn A he
  obtain ⟨G,H,hi,hr⟩ := Bin.split (l:=1) (m:=1) A he
  obtain ⟨ha,hb,hc⟩ := hi 0 0
  have e := average hd hu (G.input 0) (H.input 0) hc
  rw [Bin.sum_entropy G _ ha,Bin.sum_entropy H _ hb] at e
  rw [hr,cut,div_le_div_iff₀ (Nat.cast_pos.mpr hn) (scale_pos hd hu)]
  linarith only [e]

end AdderBounds.Spin
