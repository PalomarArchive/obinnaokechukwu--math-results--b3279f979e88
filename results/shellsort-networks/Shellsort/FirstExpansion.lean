module

public import Shellsort.WindingAverage
public import Shellsort.GoodMultiples

@[expose] public section

/-! # The first expanded gap (Lemma 4)
Each successful chain spacing has at least n/2 physical pairs. We sum the
Haar lengths of their events and compare with the exact prefix maximum.
-/

open Finset
namespace Shellsort
variable {q : ℝ} [hq : Fact (0 < q)] {n h : ℕ}

/-- At the first expanded gap the scale is at most the gap times the local
inversion budget. The winding is any circle element (equivalently, any real
rate modulo the circumference), and the list of earlier gaps is arbitrary. -/
theorem first_expanded_gap (a : AddCircle q) (prior : List ℕ)
    (hc : ∀ b ∈ prior, ‖b • a‖ < b) (hh : 0 < h) (hqn : q ≤ n)
    (hx : (h:ℝ) ≤ ‖h • a‖) :
    2 ≤ q/(h:ℝ) ∧ q/(h:ℝ) ≤ 2+256*(worst n prior h : ℝ)/n := by
  classical
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hn : 0 < (n:ℝ) := hq.out.trans_le hqn
  have hhq : (h:ℝ) ≤ q/2 := hx.trans (by
    simpa [abs_of_pos hq.out] using AddCircle.norm_le_half_period q (x:=h • a) hq.out.ne')
  constructor
  · apply (le_div_iff₀ hh').2; linarith
  let x := q/(h:ℝ)
  have hxh : x*(h:ℝ) = q := div_mul_cancel₀ _ hh'.ne'
  have x0 : 0 < x := div_pos hq.out hh'
  let K := max 1 ⌊x/8⌋₊
  have hK : K = 1 ∨ (K:ℝ)*(h:ℝ) ≤ q/8 := by
    rcases le_total ⌊x/8⌋₊ 1 with H | H
    · left; exact max_eq_left H
    · right; dsimp [K]; rw [max_eq_right H]
      have hb := Nat.floor_le (by positivity : 0 ≤ x/8)
      nlinarith [mul_le_mul_of_nonneg_right hb hh'.le]
  have hKx : x ≤ 16*(K:ℝ) := by
    have h1 : (1:ℝ) ≤ K := by exact_mod_cast (le_max_left 1 ⌊x/8⌋₊)
    have h2 : (⌊x/8⌋₊:ℝ) ≤ K := by exact_mod_cast (le_max_right 1 ⌊x/8⌋₊)
    linarith [Nat.lt_floor_add_one (x/8)]
  let G := goodMultiples (h • a) (h:ℝ) K
  have hcardG : K ≤ 2 * G.card := half_good (h • a) hh' hx K hK
  have good (k : G) : (1 ≤ k.val ∧ k.val ≤ K) ∧
      (k.val:ℝ)*(h:ℝ) ≤ ‖k.val • (h • a)‖ := by
    have H := k.property
    simpa only [G,goodMultiples,Finset.mem_filter, Finset.mem_Icc] using H
  have hkq (k : G) : ((k.val*h : ℕ):ℝ) ≤ q/2 ∧
      (q-2*h)/4 ≤ q/2-((k.val*h : ℕ):ℝ) := by
    rw [Nat.cast_mul]
    have hk := good k
    rcases hK with H|H
    · have he : k.val = 1 := by omega
      rw [he]; push_cast; constructor <;> linarith
    · have he : (k.val:ℝ) ≤ K := by exact_mod_cast hk.1.2
      constructor <;> linarith [mul_le_mul_of_nonneg_right he hh'.le, hq.out]
  let I := (k : G) × Fin (n - k.val*h)
  let L (v : I) : Fin n := ⟨v.2.val, v.2.isLt.trans_le (Nat.sub_le _ _)⟩
  let R (v : I) : Fin n := ⟨v.2.val + v.1.val*h, by have H := v.2.isLt; omega⟩
  have diff (v : I) : (R v).val-(L v).val = v.1.val*h := by simp [L,R]
  have inj : Function.Injective fun v : I => (L v,R v) := by
    rintro ⟨k,i⟩ ⟨m,j⟩ he
    have h₁ := congrArg (fun p : Fin n × Fin n => p.1.val) he
    have h₂ := congrArg (fun p : Fin n × Fin n => p.2.val) he
    change i.val = j.val at h₁
    change i.val+k.val*h = j.val+m.val*h at h₂
    rw [h₁] at h₂
    have hkm : k = m := Subtype.ext (Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel h₂))
    subst m; have hij : i = j := Fin.ext h₁; subst j; rfl
  have hpos (v : I) : L v < R v := by
    change v.2.val < v.2.val+v.1.val*h
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (good v.1).1.1 hh)
  have hdiv (v : I) : h ∣ ((R v).val-(L v).val) := by rw [diff]; exact dvd_mul_left _ _
  have hsucc (v : I) : (((R v).val-(L v).val : ℕ):ℝ) ≤ ‖((R v).val-(L v).val) • a‖ := by
    rw [diff, Nat.cast_mul, mul_smul]; exact (good v.1).2
  have hsum := winding_lengths_le a prior hc L R inj hpos hdiv hsucc
  simp_rw [diff] at hsum
  have bound (k : G) : (n:ℝ)/2 ≤ ((n-k.val*h : ℕ):ℝ) := by
    have H := (hkq k).1
    have H' : k.val*h ≤ n := by exact_mod_cast (show ((k.val*h : ℕ):ℝ) ≤ n by linarith [hq.out])
    rw [Nat.cast_sub H']; linarith
  have hI : (G.card:ℝ)*((n:ℝ)/2) ≤ (Fintype.card I : ℝ) := by
    change _ ≤ (Fintype.card (Sigma _) : ℝ)
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ _ : G, (n:ℝ)/2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k _ => bound k)
  have hr : (q-2*h)/4 ≥ 0 := by linarith
  have hj : (Fintype.card I : ℝ)*((q-2*h)/4) ≤ q * (worst n prior h : ℝ) := by
    calc
      _ = ∑ _ : I, (q-2*h)/4 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => (hkq v.1).2)
      _ ≤ _ := hsum
  have hg : (K:ℝ)/2 ≤ G.card := by
    have H : (K:ℝ) ≤ 2*(G.card:ℝ) := by exact_mod_cast hcardG
    linarith
  have hchain : (x/32)*((n:ℝ)/2)*((q-2*h)/4) ≤ q * (worst n prior h : ℝ) := by
    have HG : x/32 ≤ G.card := by linarith
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right HG (by positivity : 0 ≤ (n:ℝ)/2)).trans hI) hr).trans hj
  have H' : x * ((n:ℝ)*(q-2*h)) ≤ 256*q*(worst n prior h : ℝ) := by linarith
  have H'' := (mul_le_mul_of_nonneg_right H' hh'.le)
  have H''' : q * ((n:ℝ)*(q-2*h)) ≤ q * (256*(worst n prior h : ℝ)*h) := by
    calc
      _ = (x * ((n:ℝ)*(q-2*h)))*h := by rw [← hxh]; ring
      _ ≤ _ := H''
      _ = _ := by ring
  have H := (mul_le_mul_iff_right₀ hq.out).1 H'''
  apply (div_le_iff₀ hh').2
  field_simp [hn.ne']
  nlinarith

end Shellsort
