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

@[expose] public section

namespace ButsonTowers.ShortIntervalLengths

/-- A bounded factorization of each of three positive summands. The product
of the empty list is 1. Refining the factors into primes recovers smoothness. -/
def ThreeSmooth (κ n₀ : ℕ) : Prop := ∀ n, n₀ ≤ n →
  ∃ a b c : List ℕ, a.prod+b.prod+c.prod=n ∧
    ∀ l ∈ [a,b,c], ∀ v ∈ l, 0<v ∧ v≤(n.log2+1)^κ

private theorem raw_groups {A Y : ℕ} (a : 1≤A) (y : 1≤Y) (l : List ℕ)
    (ok : ∀ p∈l, 0<p ∧ p≤Y) :
    ∃ v : ℕ, ∃ gs : List ℕ, l.prod=v*gs.prod ∧ 0<v ∧ v≤A*Y ∧
      ∀ g∈gs, A≤g ∧ g≤A*Y := by
  induction l with
  | nil => exact ⟨1,[],by simp,by decide,Nat.one_le_iff_ne_zero.mpr (by positivity),by simp⟩
  | cons p l ih =>
    obtain ⟨v,gs,eq,vp,vc,rest⟩ := ih (fun j hj => ok j (by simp [hj]))
    obtain ⟨pp,pc⟩ := ok p (by simp)
    by_cases full : A≤v
    · refine ⟨p,v::gs,by simp [eq],pp,
        pc.trans (by simpa using Nat.mul_le_mul_right Y a),?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|h
      · exact ⟨full,vc⟩
      · exact rest _ h
    · exact ⟨p*v,gs,by simp [eq,Nat.mul_assoc],Nat.mul_pos pp vp,
        by rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) pc,rest⟩

theorem group_factors {A Y : ℕ} (a : 1≤A) (y : 1≤Y) (l : List ℕ)
    (ok : ∀ p∈l, 0<p ∧ p≤Y) :
    ∃ gs : List ℕ, gs≠[] ∧ l.prod=gs.prod ∧
      (∀ g∈gs, 0<g ∧ g≤A*(A*Y)) ∧
      (2≤gs.length → ∀ g∈gs, A≤g) := by
  obtain ⟨v,gs,eq,vp,vc,rest⟩ := raw_groups a y l ok
  have cap : A*Y ≤ A*(A*Y) := by simpa using Nat.mul_le_mul_right (A*Y) a
  cases gs with
  | nil => exact ⟨[v],by simp,by simpa using eq,by simpa using And.intro vp (vc.trans cap),by simp⟩
  | cons u tail =>
    have ucap := rest u (by simp)
    by_cases full : A≤v
    · refine ⟨v::u::tail,by simp,by simpa using eq,?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact ⟨vp,vc.trans cap⟩
        · exact ⟨by have := (rest g hg).1; omega,(rest g hg).2.trans cap⟩
      · intro _ g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact full
        · exact (rest g hg).1
    · refine ⟨v*u::tail,by simp,by simpa [Nat.mul_assoc] using eq,?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact ⟨Nat.mul_pos vp (by omega),Nat.mul_le_mul (by omega) ucap.2⟩
        · have hh := rest g (by simp [hg])
          exact ⟨by omega,hh.2.trans cap⟩
      · intro _ g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact ucap.1.trans (by simpa using Nat.mul_le_mul_right u vp)
        · exact (rest g (by simp [hg])).1

private theorem logadd {u v : ℕ} (up : 0<u) (vp : 0<v) :
    u.log2+v.log2 ≤ (u*v).log2 := by
  apply (Nat.le_log2 (Nat.mul_pos up vp).ne').mpr
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.le_log2 up.ne').mp le_rfl) ((Nat.le_log2 vp.ne').mp le_rfl)

variable {P : ℕ → ℕ → Prop}

private theorem large_groups (r : Rules P) {w B : ℕ} (weak : WeakThrough P w B)
    (v : ℕ) (l : List ℕ) (caps : ∀ g∈v::l, 2^32≤g ∧ g<2^B) :
    ∃ e, P w (2^e*(v::l).prod) ∧ 0<(v::l).prod ∧
      16*(e+2)+(if l=[] then 0 else 16) ≤ ((v::l).prod).log2 := by
  induction l generalizing v with
  | nil =>
    obtain ⟨lo,hi⟩ := caps v (by simp)
    have pos : 0<v := by omega
    obtain ⟨e,ec,p⟩ := weak v pos hi
    have log := (Nat.le_log2 pos.ne').mpr lo
    unfold excess at ec
    exact ⟨e,by simpa using p,by simpa using pos,by simp; omega⟩
  | cons u tail ih =>
    obtain ⟨lo,hi⟩ := caps v (by simp)
    have pos : 0<v := by omega
    obtain ⟨i,ic,p⟩ := weak v pos hi
    have log := (Nat.le_log2 pos.ne').mpr lo
    unfold excess at ic
    obtain ⟨j,z,jp,jc⟩ := ih u (fun g hg => caps g (by simp [hg]))
    have sumlog := logadd pos jp
    refine ⟨i+j+1,?_,by simpa only [List.prod_cons] using Nat.mul_pos pos jp,?_⟩
    · have h := r.product p z
      simpa only [List.prod_cons,pow_succ,pow_add,Nat.mul_assoc,Nat.mul_comm,
        Nat.mul_left_comm] using h
    · simp only [List.cons_ne_nil,ite_false]
      change 16*(i+j+1+2)+16 ≤ (v*(u::tail).prod).log2
      split at jc <;> omega

theorem summand_budget (r : Rules P) {w B n Y : ℕ} (weak : WeakThrough P w B)
    (big : 48≤B) (nl : 2^B≤n) (yc : 2^32*(2^32*Y) < 2^(B-16))
    (yp : 1≤Y) (l : List ℕ) (small : ∀ p∈l, 0<p ∧ p≤Y) (un : l.prod≤n) :
    ∃ e, e+1 ≤ excess n ∧ P w (2^e*l.prod) := by
  obtain ⟨gs,ne,eqn,cap,large⟩ := group_factors (by decide : 1≤2^32) yp l small
  cases gs with
  | nil => contradiction
  | cons v tail =>
    have pos : 0<n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) nl
    have nb := (Nat.le_log2 pos.ne').mpr nl
    have limits (g) (hg : g∈v::tail) := (cap g hg).2.trans_lt yc
    cases tail with
    | nil =>
      have vl := limits v (by simp)
      have vp := (cap v (by simp)).1
      have lg := (Nat.log2_lt vp.ne').mpr vl
      obtain ⟨e,ec,p⟩ := weak v vp (vl.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have eq : l.prod=v := by simpa using eqn
      exact ⟨e,by unfold excess at *; omega,eq ▸ p⟩
    | cons u rest =>
      obtain ⟨e,p,jp,le⟩ := large_groups r weak v (u::rest) (fun g hg =>
        ⟨large (by simp) g hg,(limits _ hg).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩)
      have mono : ((v::u::rest).prod).log2 ≤ n.log2 := by
        apply (Nat.le_log2 pos.ne').mpr
        exact ((Nat.le_log2 jp.ne').mp le_rfl).trans (eqn ▸ un)
      simp only [List.cons_ne_nil,ite_false] at le
      exact ⟨e,by unfold excess; omega,eqn ▸ p⟩

theorem weak_step_from_smooth (r : Rules P) {w B t κ n₀ : ℕ} (hw : 1≤w)
    (smooth : ThreeSmooth κ n₀) (weak : WeakThrough P w B)
    (large : 48≤B) (base : n₀≤2^B)
    (cap : 2^32*(2^32*t^κ) < 2^(B-16)) :
    WeakThrough P (3*w+2) t := by
  intro n pos bound
  by_cases tiny : n<2^B
  · obtain ⟨e,he,p⟩ := weak _ pos tiny
    exact ⟨e,he,r.widen (by omega) p⟩
  obtain ⟨a,b,c,eq,factors⟩ := smooth n (by omega)
  have budget (l : List ℕ) (mem : l∈[a,b,c]) (le : l.prod≤n) :
      ∃ e, e+1 ≤ excess n ∧ P w (2^e*l.prod) := by
    have bit := (Nat.log2_lt pos.ne').mpr bound
    have tc : 1 ≤ t := by omega
    apply summand_budget r weak large (by omega) cap (one_le_pow_of_one_le tc κ) l _ le
    intro j hj
    obtain ⟨hp,hy⟩ := factors l mem j hj
    exact ⟨hp,hy.trans (Nat.pow_le_pow_left (by omega) _)⟩
  obtain ⟨i,hi,pa⟩ := budget a (by simp) (by omega)
  obtain ⟨j,hj,pb⟩ := budget b (by simp) (by omega)
  obtain ⟨k,hk,pc⟩ := budget c (by simp) (by omega)
  have joined := pack_three r hw (E := excess n) (by omega : i≤excess n) hj hk pa pb pc
  rw [eq] at joined
  exact ⟨excess n,le_rfl,joined⟩

end ButsonTowers.ShortIntervalLengths
