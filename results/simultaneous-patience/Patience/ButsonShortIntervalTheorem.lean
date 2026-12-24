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
public import Patience.ButsonShortIntervalExact
public import Patience.ButsonShortIntervalSmooth
public import Patience.ButsonShortIntervalPacketOperations
public import Patience.ButsonShortIntervalPacketWiden

@[expose] public section

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths ShortIntervalPacket

/-- The two-sided packet predicate needed by recursive operations. -/
def PacketAt (w q : ℕ) : Prop :=
  ∃ (v : ℕ) (pos : NeZero q), w=v+1 ∧
    ∃ s : @Certificate q v pos, ∀ t, twoColours (s.taps t).transpose

theorem packetAt_order {w q : ℕ} (p : PacketAt w q) : HadamardExists (2^w*q) := by
  obtain ⟨v,pos,rfl,s,_⟩ := p
  let _ := pos
  exact s.order

theorem packetAt_unit : PacketAt 1 1 := by
  let V : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℚ :=
    fun i j => if i.2=1 ∧ j.2=1 then -1 else 1
  have col : twoColours V := by
    intro row colour
    refine ⟨0,?_,?_⟩
    · dsimp [V]; split <;> simp
    · intro b ne
      exact (ne (Subsingleton.elim ..)).elim
  have symm : V.transpose=V := by
    ext i j
    change (if j.2=1 ∧ i.2=1 then (-1:ℚ) else 1) = (if i.2=1 ∧ j.2=1 then -1 else 1)
    simp only [and_comm]
  refine ⟨0,inferInstance,rfl,⟨fun _ => V,fun _ => col,?_,?_⟩,fun _ => symm ▸ col⟩
  · have gram : V.transpose*V=(2:ℚ) • 1 := by
      ext ⟨i,u⟩ ⟨j,v⟩
      fin_cases i
      fin_cases j
      fin_cases u <;> fin_cases v <;> decide +kernel
    simp [gram]
  · intro t ht
    exact (ht (Subsingleton.elim ..)).elim

theorem packetAt_widen {w W q : ℕ} (le : w≤W) (p : PacketAt w q) : PacketAt W q := by
  obtain ⟨v,pos,rfl,s,cols⟩ := p
  let _ := pos
  obtain ⟨t,tc⟩ := widen_certificate s cols (by omega : v≤W-1)
  exact ⟨W-1,pos,by omega,t,tc⟩

/-- The two open interfaces are the smooth representation theorem and
closure of actual two-sided certificates under the specified packet operations. -/
theorem packet_widths_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    UniformPacketWidths PacketAt := by
  let c := κ+n₀+128
  let K := 2^(2*c)
  let ops : Rules PacketAt := ⟨packetAt_unit,packetAt_widen,product,insert⟩
  have cp : 128≤c := by dsimp [c]; omega
  have ck : κ≤c := by dsimp [c]; omega
  have c₀ : n₀≤c := by dsimp [c]; omega
  have bound : c*c ≤ K := by
    have h := (Nat.lt_two_pow_self (n := c)).le
    simpa [K,two_mul,pow_add] using Nat.mul_le_mul h h
  have cK : c≤K := by nlinarith
  apply packet_widths_of_weak_steps ops K (by omega)
  intro i w hw old
  let T := tower i
  have tlo : 2≤T := by dsimp [T]; have := level_le i; omega
  have KT : K ≤ K*T := by
    simpa using Nat.mul_le_mul_left K (by omega : 1≤T)
  have kT : κ*T≤K*T := Nat.mul_le_mul_right _ (by omega)
  have kc : κ*c≤K := (Nat.mul_le_mul_right c ck).trans bound
  have scale : 8*K*tower (i+1) = 2^(3+2*c+T) := by
    change 8*2^(2*c)*2^T = _
    simp only [pow_add]
    norm_num
  apply weak_step_from_smooth ops hw smooth old
  · change 48≤8*K*T
    rw [Nat.mul_assoc]
    omega
  · have nb := Nat.lt_two_pow_self (n := 8*K*T)
    change n₀ ≤ 2^(8*K*T)
    rw [Nat.mul_assoc] at nb ⊢
    omega
  · rw [scale,← pow_mul,show (2:ℕ)^32*(2^32*2^((3+2*c+T)*κ))=
        2^(64+(3+2*c+T)*κ) by rw [← pow_add,← pow_add]; congr 1; omega]
    apply Nat.pow_lt_pow_right (by decide)
    change 64+(3+2*c+T)*κ < 8*K*T-16
    rw [Nat.mul_assoc 8 K T]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 c κ,Nat.mul_comm c κ,Nat.mul_comm T κ]
    omega

theorem dyadic_orders_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    UniformDyadicOrders := by
  exact (packet_widths_from_smooth product insert smooth).orders packetAt_order

theorem short_interval_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) := by
  exact (dyadic_orders_from_smooth product insert smooth).shortInterval

end ButsonTowers.ShortIntervalBound
