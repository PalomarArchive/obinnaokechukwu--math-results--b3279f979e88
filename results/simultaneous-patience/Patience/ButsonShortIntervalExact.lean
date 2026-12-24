module
/-
Adapted from Butson Towers, commit 6e57f674312be145bea45dc99ca57f6bf7a66183.
MIT License

Copyright (c) 2020 Sasha Kolpakov
Copyright (c) 2026 OpenAI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Patience.ButsonShortIntervalBound

@[expose] public section

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths

variable {P : ℕ → ℕ → Prop}

/-- An odd part of at most t bits needs at most log₂(t) excess at this width. -/
theorem logarithmic_excess (r : Rules P) {w t h : ℕ} (hw : 1 ≤ w)
    (odd : Odd h) (bound : h < 2^t) (weak : WeakThrough P w (8*t)) :
    ∃ e ≤ t.log2, P (2*w+3) (2^e*h) := by
  have pos : 0<h := by obtain ⟨k,hk⟩ := odd; omega
  let s := h.log2+1
  have st : s ≤ t := (Nat.log2_lt pos.ne').mpr bound
  by_cases small : s<8
  · have bitcap : t ≤ 8*t := by omega
    obtain ⟨e,he,z⟩ := weak h pos (bound.trans_le (Nat.pow_le_pow_right (by decide) bitcap))
    have ez : e=0 := by unfold excess at he; dsimp [s] at small; omega
    exact ⟨e,by omega,r.widen (by omega) z⟩
  let d := s.log2-2
  have loglo : 3 ≤ s.log2 := (Nat.le_log2 (by omega : s ≠ 0)).mpr (by omega)
  have power : 2^s.log2=4*2^d := by
    rw [show s.log2=2+d by dsimp [d]; omega, pow_add]
    rfl
  have pLo := (Nat.le_log2 (by omega : s≠0)).mp (le_refl s.log2)
  have pHi := (Nat.log2_lt (by omega : s≠0)).mp (Nat.lt_succ_self s.log2)
  rw [power] at pLo
  rw [pow_succ,power] at pHi
  have base : 2^h.log2 ≤ h := (Nat.le_log2 pos.ne').mp (le_refl _)
  have room : 2^(2*2^d-2) < h := by
    apply lt_of_lt_of_le _ base
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [s] at pLo
    have := Nat.two_pow_pos d
    omega
  have k : 2^d ≤ t := by omega
  have ww : WeakThrough P w (8*2^d) := fun n hn hnl =>
    weak n hn (hnl.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have bits : h < 2^(8*2^d) := (Nat.log2_lt pos.ne').mp (by dsimp [s] at pHi; omega)
  have le : d ≤ t.log2 := by
    apply (Nat.le_log2 (by omega : t ≠ 0)).mpr
    exact k
  exact ⟨d,le,reduce_excess r hw odd ww room bits⟩

/-- Remove all excess using an exact short residue. The eightfold lookahead
in the weak bit cutoff allows a single bound for all chosen dyadic scales. -/
theorem exact_step (r : Rules P) {f w t B : ℕ} (hw : 1 ≤ w)
    (room : 1+t.log2 ≤ B) (weak : WeakThrough P w (8*t)) (old : ExactThrough P f B) :
    ExactThrough P (2*w+f+4) t := by
  intro n hn nr
  obtain ⟨v,q,odd,hnq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hp : 0<q := by obtain ⟨k,h⟩ := odd; omega
  have qn : q ≤ n := by
    rw [hnq]
    simpa using Nat.mul_le_mul_right q (Nat.one_le_two_pow (n := v))
  have get : P (2*w+f+4) q := by
    let K := 1+t.log2
    let b := q % 2^K
    have blt : b < 2^K := Nat.mod_lt _ (Nat.two_pow_pos _)
    have dvd : 2 ∣ 2^K := by simp [K,pow_add]
    have oddB : Odd b := Nat.odd_iff.mpr (by
      dsimp [b]
      rw [Nat.mod_mod_of_dvd _ dvd]
      exact Nat.odd_iff.mp odd)
    have bp : 0<b := by obtain ⟨k,h⟩ := oddB; omega
    have center := old b bp (blt.trans_le (Nat.pow_le_pow_right (by decide) room))
    by_cases done : q=b
    · exact done ▸ r.widen (by omega) center
    have quot : q/2^K ≠ 0 := by
      have eq := Nat.mod_add_div q (2^K)
      intro h
      simp [h] at eq
      exact done eq.symm
    obtain ⟨u,h,oh,decomp⟩ := Nat.exists_eq_two_pow_mul_odd quot
    have form : 2^(K+u)*h+b=q := by
      rw [pow_add,Nat.mul_assoc,← decomp, Nat.add_comm]
      exact Nat.mod_add_div ..
    have ht : h < 2^t := by
      have hh := Nat.mul_le_mul_right h (Nat.one_le_two_pow (n := K+u))
      simp only [one_mul] at hh
      omega
    obtain ⟨e,leE,side⟩ := logarithmic_excess r hw oh ht weak
    have out := restore_exact r (by omega : 1≤2*w+3)
      (by dsimp [K]; omega : e<K+u) side center
    rw [form] at out
    convert out using 1
    omega
  rw [hnq]
  exact length_double r (by omega) get v

theorem next_scale_room (K i : ℕ) (big : 2 ≤ K) :
    1 + (K*tower (i+1)).log2 ≤ K*tower i := by
  let T := tower i
  have l : 2≤T := by dsimp [T]; have := level_le i; omega
  have kl : K+T ≤ K*T := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le big
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le l
    rw [ea,eb]
    nlinarith
  have hk := Nat.lt_two_pow_self (n := K)
  have hmul := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos T)
  rw [← pow_add] at hmul
  change 1+(K*2^T).log2 ≤ K*T
  have := (Nat.log2_lt (by positivity : K*2^T≠0)).mpr hmul
  omega

theorem packet_widths_of_weak_steps (r : Rules P) (K : ℕ) (big : 2 ≤ K)
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1))) :
    UniformPacketWidths P := by
  apply packet_widths_of_steps r K (by omega) weakStep
  intro i w f hw _ weak old
  apply exact_step r hw (next_scale_room K i big) _ old
  simpa [Nat.mul_assoc] using weak

theorem dyadic_orders_of_weak_steps (r : Rules P) (K : ℕ) (big : 2 ≤ K)
    (spread : ∀ {w q}, P w q → HadamardExists (2^w*q))
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1))) :
    UniformDyadicOrders := by
  exact (packet_widths_of_weak_steps r K big weakStep).orders spread

theorem interval_of_weak_steps (r : Rules P) (K : ℕ) (big : 2 ≤ K)
    (spread : ∀ {w q}, P w q → HadamardExists (2^w*q))
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1))) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) := by
  exact (dyadic_orders_of_weak_steps r K big spread weakStep).shortInterval

end ButsonTowers.ShortIntervalBound
