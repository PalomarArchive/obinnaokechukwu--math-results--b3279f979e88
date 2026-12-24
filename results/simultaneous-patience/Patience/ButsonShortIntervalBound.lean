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
public import Patience.ButsonShortIntervalLengths
public import Patience.ButsonShortIntervalPacket

@[expose] public section

/-! A tower with initial height two defines the paper's iterated logarithm
on real arguments by its exact threshold values. -/

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths

def tower : ℕ → ℕ
  | 0 => 2
  | i+1 => 2^(tower i)

theorem level_le (i : ℕ) : i+2 ≤ tower i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := Nat.lt_two_pow_self (n := tower i)
    change _ ≤ 2^(tower i)
    omega

theorem exists_level (x : ℝ) : ∃ i : ℕ, x ≤ tower i := by
  refine ⟨⌈x⌉₊, (Nat.le_ceil x).trans ?_⟩
  exact_mod_cast (show ⌈x⌉₊ ≤ tower ⌈x⌉₊ by have := level_le ⌈x⌉₊; omega)

noncomputable def logStar (x : ℝ) : ℕ := Nat.find (exists_level x)

theorem le_tower_logStar (x : ℝ) : x ≤ tower (logStar x) := Nat.find_spec (exists_level x)

def ExactThrough (P : ℕ → ℕ → Prop) (w bits : ℕ) : Prop :=
  ∀ n, 0 < n → n < 2^bits → P w n

variable {P : ℕ → ℕ → Prop}

theorem uniform_base (r : Rules P) (bits : ℕ) :
    ∃ w, 1 ≤ w ∧ ExactThrough P w bits := by
  have single (n : ℕ) (hn : 0<n) : ∃ w, 1 ≤ w ∧ P w n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · exact ⟨1,by decide,h1 ▸ r.unit⟩
      by_cases h2 : n = 2
      · exact ⟨1,by decide,h2 ▸ (by simpa using r.product r.unit r.unit)⟩
      obtain ⟨w,h,wit⟩ := ih (n-2) (by omega) (by omega)
      have z := r.insert r.unit wit
      rw [show 2*1+(n-2)=n by omega] at z
      exact ⟨_,by omega,z⟩
  have many (b : ℕ) : ∃ w, 1 ≤ w ∧ ∀ n, 0<n → n≤b → P w n := by
    induction b with
    | zero => exact ⟨1,by decide,fun n h k => by omega⟩
    | succ b ih =>
      obtain ⟨w,hw,prior⟩ := ih
      obtain ⟨v,hv,new⟩ := single (b+1) (by omega)
      refine ⟨max w v,hw.trans (le_max_left ..),fun n hn hnb => ?_⟩
      by_cases eq : n=b+1
      · exact eq ▸ r.widen (le_max_right ..) new
      · exact r.widen (le_max_left ..) (prior n hn (by omega))
  obtain ⟨w,hw,good⟩ := many (2^bits)
  exact ⟨w,hw,fun n hn small => good n hn small.le⟩

/-- One exponent bound works for the odd parts of all integers up to x+1. -/
def UniformDyadicOrders : Prop := ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x →
  ShortIntervals.OddWidthThrough (⌊x⌋₊+1) (C*3^logStar x)

/-- The proof supplies the finite packet itself at every admissible input length. -/
def UniformPacketWidths (P : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x →
  ∀ q ≤ ⌊x⌋₊+1, Odd q → ∃ e ≤ C*3^logStar x, P e q

theorem UniformPacketWidths.orders (h : UniformPacketWidths P)
    (spread : ∀ {w q}, P w q → HadamardExists (2^w*q)) : UniformDyadicOrders := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,fun x hx q hq odd => ?_⟩
  obtain ⟨w,b,p⟩ := hc x hx q hq odd
  exact ⟨w,b,spread p⟩

theorem UniformDyadicOrders.shortInterval (h : UniformDyadicOrders) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x hx => ShortIntervals.short_interval hx (hC x hx)⟩

theorem UniformDyadicOrders.prescribed (h : UniformDyadicOrders) :
    ∃ C : ℕ, ∀ q : ℕ, 0<q → ∀ e : ℕ, C*3^logStar (q:ℝ) ≤ e →
      HadamardExists (2^e*q) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun q hq e he => ?_⟩
  have bound := hC (q:ℝ) (by positivity)
  have base := ShortIntervals.whole_grid bound hq (by simp)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    ShortIntervals.dyadic_multiple base d

/-- The hypotheses are two width improvements for lengths on successive
tower scales. The conclusion constructs the order for each real x and
sets the single constant C from the initial finite range. -/
theorem packet_widths_of_steps (r : Rules P) (K : ℕ) (positiveK : 1 ≤ K)
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1)))
    (exactStep : ∀ i w f, 1 ≤ w → 1 ≤ f →
      WeakThrough P w (8*K*tower (i+1)) → ExactThrough P f (K*tower i) →
      ExactThrough P (2*w+f+4) (K*tower (i+1))) :
    UniformPacketWidths P := by
  obtain ⟨base,hbase,small⟩ := uniform_base r (8*K*tower 0)
  let W : ℕ → ℕ := Nat.rec base (fun _ w => 3*w+2)
  let F : ℕ → ℕ := Nat.rec base (fun i f => 2*W (i+1)+f+4)
  have levels (i : ℕ) : 1 ≤ W i ∧ 1 ≤ F i ∧ WeakThrough P (W i) (8*K*tower i) ∧
      ExactThrough P (F i) (K*tower i) := by
    induction i with
    | zero =>
      refine ⟨hbase,hbase,?_,?_⟩
      · exact fun n hn lt => ⟨0,Nat.zero_le _,by simpa [W] using small n hn lt⟩
      · intro n hn lt
        have : K*tower 0 ≤ 8*K*tower 0 := by
          apply Nat.mul_le_mul_right
          omega
        exact small n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) this))
    | succ i ih =>
      have nw := weakStep i (W i) ih.1 ih.2.2.1
      have hw : 1 ≤ W (i+1) := by change 1 ≤ 3*W i+2; omega
      have hf : 1 ≤ F (i+1) := by change 1 ≤ 2*W (i+1)+F i+4; omega
      exact ⟨hw,hf,nw,exactStep i (W (i+1)) (F i) hw ih.2.1 nw ih.2.2.2⟩
  refine ⟨4*(W 0+F 0+1),fun x hx => ?_⟩
  intro q bound odd
  let i := logStar x
  have le : ⌊x⌋₊ ≤ tower i := (Nat.floor_le_of_le (le_tower_logStar x))
  have two : 2 ≤ tower i := by have := level_le i; omega
  have gap : tower i + 1 < 2^(K*tower i) := by
    have gap' (z : ℕ) (hz : 2 ≤ z) : z+1 < 2^z := by
      induction z with
      | zero => omega
      | succ z ih =>
        by_cases h : z<2
        · have eq : z=1 := by omega
          subst z
          decide
        · specialize ih (by omega)
          rw [pow_succ]
          omega
    exact (gap' _ two).trans_le (Nat.pow_le_pow_right (by decide)
      (by simpa using Nat.mul_le_mul_right (tower i) positiveK))
  have pos : 0<q := by obtain ⟨j,h⟩ := odd; omega
  have order := (levels i).2.2.2 q pos (by omega)
  have lim := (ShortIntervals.width_recurrences W F (fun _ => le_rfl)
    (fun _ => le_rfl) i).2
  exact ⟨F i,by simpa [Nat.mul_assoc] using lim,order⟩

theorem dyadic_orders_of_steps (r : Rules P) (K : ℕ) (positiveK : 1 ≤ K)
    (spread : ∀ {w q}, P w q → HadamardExists (2^w*q))
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1)))
    (exactStep : ∀ i w f, 1 ≤ w → 1 ≤ f →
      WeakThrough P w (8*K*tower (i+1)) → ExactThrough P f (K*tower i) →
      ExactThrough P (2*w+f+4) (K*tower (i+1))) :
    UniformDyadicOrders := by
  exact (packet_widths_of_steps r K positiveK weakStep exactStep).orders spread

theorem interval_of_steps (r : Rules P) (K : ℕ) (positiveK : 1 ≤ K)
    (spread : ∀ {w q}, P w q → HadamardExists (2^w*q))
    (weakStep : ∀ i w, 1 ≤ w → WeakThrough P w (8*K*tower i) →
      WeakThrough P (3*w+2) (8*K*tower (i+1)))
    (exactStep : ∀ i w f, 1 ≤ w → 1 ≤ f →
      WeakThrough P w (8*K*tower (i+1)) → ExactThrough P f (K*tower i) →
      ExactThrough P (2*w+f+4) (K*tower (i+1))) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) := by
  exact (dyadic_orders_of_steps r K positiveK spread weakStep exactStep).shortInterval

end ButsonTowers.ShortIntervalBound
