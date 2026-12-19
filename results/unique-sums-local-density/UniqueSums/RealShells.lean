module

public import UniqueSums.CellRealization

@[expose] public section

/-! # Upgrading dyadic counts to two-sided power laws at every real scale
Two specific depth-two cells suffice. For x between 2p and 4p, either [3p,4p)
or [4p,6p) is contained in [x,2x); all its points are below 8p. -/
namespace UniqueSums
open scoped Classical

theorem shallow_cell_le_window (A : Set ℕ) {n k j : ℕ} {x : ℝ}
    (hl : x ≤ (j*2^(n-k):ℕ)) (hr : (((j+1)*2^(n-k):ℕ):ℝ) ≤ 2*x) :
    ((dyadicCell A n k j).card:ℝ) ≤ halfOpenCount A x (2*x) := by
  unfold halfOpenCount
  exact_mod_cast Finset.card_le_card (s:=dyadicCell A n k j) (by
    intro a ha; obtain ⟨ht,hm⟩:=Finset.mem_filter.mp ha
    obtain ⟨ha1,ha2⟩:=Finset.mem_Ico.mp ht
    have hrl := (show (j*2^(n-k):ℕ) ≤ (a:ℝ) by exact_mod_cast ha1)
    have hrr := (show (a:ℝ)<((j+1)*2^(n-k):ℕ) by exact_mod_cast ha2)
    have hh := hrr.trans_le hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hh.le)),hm,hl.trans hrl,hh⟩)

theorem window_le_binary (A : Set ℕ) (n : ℕ) {x : ℝ} (hx : 2*x≤(2:ℝ)^n) :
    halfOpenCount A x (2*x) ≤ (((Finset.range (2^n)).filter (·∈A)).card:ℝ) := by
  unfold halfOpenCount
  exact_mod_cast Finset.card_le_card (t:=((Finset.range (2^n)).filter (·∈A))) (by
    intro a ha; obtain ⟨_,hm,_,hu⟩:=Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hu.trans_le hx),hm⟩)

theorem shallow_regularity (A : Set ℕ) {α c R : ℝ} (hα : 0<α) (hc : 0<c) (N : ℕ)
    (upper : ∀ n : ℕ, (((Finset.range (2^n)).filter (·∈A)).card:ℝ) ≤ (2:ℝ)^(α*n+R))
    (lower : ∀ n ≥ N, ∀ j : ℕ, 2≤j → j<4 →
      c/8*(2:ℝ)^(α*n) ≤ (dyadicCell A n 2 j).card) :
    ∃ b>(0:ℝ), ∃ B>(0:ℝ), ∃ X : ℝ, ∀ x≥X,
    b*x^α≤halfOpenCount A x (2*x) ∧ halfOpenCount A x (2*x)≤B*x^α := by
  have cp (n : ℕ) : (2:ℝ)^(α*n)=((2:ℝ)^n)^α := by
    rw [mul_comm α,Real.rpow_mul (by norm_num),Real.rpow_natCast]
  refine ⟨c/8,by positivity,(2:ℝ)^R*(4:ℝ)^α,by positivity,(2:ℝ)^(N+2),?_⟩
  intro x hx
  have hx1 : 1≤x := le_trans (one_le_pow₀ (by norm_num : 1≤(2:ℝ))) hx
  obtain ⟨q,hq,hq'⟩ := exists_nat_pow_near hx1 (by norm_num : (1:ℝ)<2)
  have hqN : N+2≤q := by
    by_contra! h; have := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show q+1≤N+2 by omega)
    linarith
  let a:=q-1
  have he : q=a+1 := by dsimp [a]; omega
  have h2 : (2:ℝ)^(a+1)=2*(2:ℝ)^a := by ring
  have h4 : (2:ℝ)^(a+2)=4*(2:ℝ)^a := by ring
  have h8 : (2:ℝ)^(a+3)=8*(2:ℝ)^a := by ring
  rw [he,h2] at hq; rw [he,show a+1+1=a+2 by omega,h4] at hq'
  have pw : ∀ n : ℕ, x≤(2:ℝ)^n → x^α≤(2:ℝ)^(α*n) := by
    intro n hn; rw [cp]; exact Real.rpow_le_rpow (by linarith) hn hα.le
  constructor
  · by_cases h : x≤3*(2:ℝ)^a
    · have low := lower (a+2) (by omega) 3 (by decide) (by decide)
      have inside := shallow_cell_le_window A (n:=a+2) (k:=2) (j:=3) (x:=x)
        (by simp; norm_num at *; linarith) (by simp; norm_num at *; linarith)
      exact (mul_le_mul_of_nonneg_left (pw _ (by rw [h4]; linarith)) (by positivity)).trans (low.trans inside)
    · have low := lower (a+3) (by omega) 2 (by decide) (by decide)
      have e : a+3-2=a+1 := by omega
      have inside := shallow_cell_le_window A (n:=a+3) (k:=2) (j:=2) (x:=x)
        (by rw [e]; push_cast; rw [h2]; linarith) (by rw [e]; push_cast; rw [h2]; linarith)
      exact (mul_le_mul_of_nonneg_left (pw _ (by rw [h8]; linarith)) (by positivity)).trans (low.trans inside)
  · calc halfOpenCount A x (2*x) ≤ _ := window_le_binary A (a+3) (by rw [h8]; linarith)
         _ ≤ (2:ℝ)^(α*(a+3:ℕ)+R) := upper _
         _ = (2:ℝ)^R*((2:ℝ)^(a+3))^α := by rw [Real.rpow_add (by norm_num),cp,mul_comm]
         _ ≤ (2:ℝ)^R*(4*x)^α := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow (by positivity) (by rw [h8]; linarith) hα.le) (by positivity)
         _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0≤x)]; ring

end UniqueSums
