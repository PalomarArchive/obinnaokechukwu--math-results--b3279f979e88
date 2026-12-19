module

public import Shellsort.PrattSchedule

@[expose] public section

/-! # The simultaneous size and depth bounds for Pratt's networks (Theorem 1)
The same concrete list of passes meets both upper bounds. The lower bounds
apply to every complete-pass network; no monotonicity of its gaps is assumed.
-/
open Real Finset
namespace Shellsort.Pratt
open Network
variable {n b : ℕ}

/-- The sharper count from §5, using both 2 and 3 separately. -/
theorem smooth_count (hb : 0<b) (hbn : b≤n) :
    ((smooth n b).card:ℝ) ≤ (1+log ((n:ℝ)/b)/log 2)*(1+log ((n:ℝ)/b)/log 3) := by
  classical
  have hbp : 0<(b:ℝ) := by exact_mod_cast hb
  let X := log ((n:ℝ)/b)
  have hX : 0≤X := log_nonneg ((le_div_iff₀ hbp).2 (by simp; exact_mod_cast hbn))
  let U (d : ℕ) := ⌊X/log (d:ℝ)⌋₊ + 1
  have ind (d k : ℕ) (hd : 1<d) (hpow : b*d^k≤n) : k<U d := by
    apply Nat.lt_succ_of_le; apply Nat.le_floor
    have hdp : (1:ℝ)<d := by exact_mod_cast hd
    apply (le_div_iff₀ (log_pos hdp)).2
    rw [←log_pow]
    apply log_le_log (by positivity)
    apply (le_div_iff₀ hbp).2
    exact_mod_cast (show d^k*b≤n by rwa [Nat.mul_comm])
  let bank := range (U 2) ×ˢ range (U 3)
  let val (t : ℕ × ℕ) := b*2^t.1*3^t.2
  have hsub : smooth n b ⊆ bank.image val := by
    intro h hh
    obtain ⟨hn,u,v,rfl⟩ := mem_smooth.1 hh
    have h₂ : b*2^u ≤ b*2^u*3^v := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : b*3^v ≤ b*2^u*3^v := by
      calc _ ≤ b*3^v*2^u := Nat.le_mul_of_pos_right _ (by positivity)
           _ = _ := by ring
    exact mem_image.2 ⟨(u,v),mem_product.2 ⟨mem_range.2 (ind _ _ (by decide) (h₂.trans hn.le)),
      mem_range.2 (ind _ _ (by decide) (h₃.trans hn.le))⟩,rfl⟩
  have hh := (Finset.card_le_card hsub).trans card_image_le
  simp only [bank,card_product,card_range] at hh
  have hR : ((smooth n b).card:ℝ) ≤ (U 2:ℝ)*(U 3:ℝ) := by exact_mod_cast hh
  have hu (d : ℕ) (hd : (1:ℝ)<d) : (U d:ℝ) ≤ 1+X/log d := by
    dsimp [U]; push_cast
    linarith [Nat.floor_le (div_nonneg hX (log_pos hd).le)]
  exact hR.trans (mul_le_mul (hu _ (by norm_num)) (hu _ (by norm_num)) (by positivity)
    (by have H := hu 2 (by norm_num); exact (Nat.cast_nonneg _).trans H))

theorem schedule_cost (hb : 0<b) :
    size (schedule n b hb) ≤ n*(smooth n b).card ∧
    depth (schedule n b hb) = 2*(smooth n b).card := by
  let P := schedule n b hb
  have hc : (gaps P).length=(smooth n b).card := by rw [show gaps P = order n b from gap_list _]; exact length_sort _
  have hpass (j : Fin (gaps P).length) : (passAt P j).size≤n ∧ (passAt P j).depth=2 := by
    have hp : passAt P j ∈ schedule n b hb := List.get_mem _ _
    obtain ⟨h,_,hE⟩ := List.mem_map.1 hp
    rw [←hE]; exact ⟨pass_size _ _,pass_depth _ _⟩
  constructor
  · calc
      size P ≤ ∑ _ : Fin (gaps P).length, n := sum_le_sum fun j _ => (hpass j).1
      _ = _ := by simp [hc,Nat.mul_comm]
  · calc
      depth P = ∑ _ : Fin (gaps P).length, 2 := sum_congr rfl fun j _ => (hpass j).2
      _ = _ := by simp [hc,Nat.mul_comm]

theorem quadratic_count (hb : 0<b) (hbn : 2*b≤n) :
    ((smooth n b).card:ℝ) ≤ (4/(log 2)^2)*(log ((n:ℝ)/b))^2 := by
  have hbp : 0<(b:ℝ) := by exact_mod_cast hb
  have hX : log 2 ≤ log ((n:ℝ)/b) := log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hbp).2 (by exact_mod_cast hbn))
  let X := log ((n:ℝ)/b)
  have hX' : log 2 ≤ X := hX
  have h₂ : 0<log 2 := log_pos (by norm_num)
  have h₃ : 0<log 3 := log_pos (by norm_num)
  have hXn : 0≤X := h₂.le.trans hX'
  have hu : 1 ≤ X/log 2 := (le_div_iff₀ h₂).2 (by simpa using hX')
  have hv : X/log 3 ≤ X/log 2 := div_le_div_of_nonneg_left hXn h₂ (log_le_log (by norm_num) (by norm_num))
  have hc := smooth_count hb (show b≤n by omega)
  apply hc.trans
  calc
    _ ≤ (2*(X/log 2))*(2*(X/log 2)) := mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)
    _ = _ := by change _ = 4/(log 2)^2*X^2; ring

end Shellsort.Pratt

namespace Shellsort.Network
open Pratt
universe u

/-- The full simultaneous statement: uniform lower bounds for every successful
network and one fixed network which attains the two matching upper bounds and
works on all linearly ordered key types. -/
theorem optimality {n b : ℕ} (hb : 0<b) (hbn : 2*b≤n) :
    (∀ P : List (Pass n), CompletePerm P → OrdersPerm P b →
      (n:ℝ)*(log ((n:ℝ)/b))^2 ≤ 264*size P ∧ (log ((n:ℝ)/b))^2 ≤ 132*depth P) ∧
    ∃ P : List (Pass n), (∀ (α : Type u) [LinearOrder α], CompleteOn P α ∧ Orders P b α) ∧
      (size P:ℝ) ≤ n*(4/(log 2)^2)*(log ((n:ℝ)/b))^2 ∧
      (depth P:ℝ) ≤ (8/(log 2)^2)*(log ((n:ℝ)/b))^2 := by
  refine ⟨fun P hc hs => optimal_lower_perm P hb hbn hc hs, schedule n b hb,
    fun α _ => schedule_correct hb (by omega),?_,?_⟩
  · have h := (schedule_cost (n:=n) hb).1
    have H : (size (schedule n b hb):ℝ) ≤ (n:ℝ)*((smooth n b).card:ℝ) := by exact_mod_cast h
    have hq := quadratic_count hb hbn
    exact H.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n))
  · have h := (schedule_cost (n:=n) hb).2
    have H : (depth (schedule n b hb):ℝ) = 2*((smooth n b).card:ℝ) := by exact_mod_cast h
    rw [H]; calc
      _ ≤ 2*((4/(log 2)^2)*(log ((n:ℝ)/b))^2) := mul_le_mul_of_nonneg_left (quadratic_count hb hbn) (by norm_num)
      _ = _ := by ring

end Shellsort.Network
