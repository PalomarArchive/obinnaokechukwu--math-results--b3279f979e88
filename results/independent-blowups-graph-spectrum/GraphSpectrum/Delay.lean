module

public import GraphSpectrum.Capacity

@[expose] public section

/-!
# One-block delay

Lemma 8.2. Confusable outputs force equality of each successive input
block. Start with a fixed outer word, then read the current inner word
under the equal outer words and test the current outer word one block
later. The number of guard blocks is one, independent of message length.
-/

namespace GraphSpectrum
namespace Delay

variable {X Y : Graph} {A : Type} {n k : ℕ}
  (e : A → Fin n → X.V × Y.V) (x : X.V) (y : Y.V)

private def outer (w : Fin k → A) (j : Fin (k+1)) (i : Fin n) : X.V :=
  Fin.cons (α := fun _ => X.V) x (fun s => (e (w s) i).1) j

private def inner (w : Fin k → A) (j : Fin (k+1)) (i : Fin n) : Y.V :=
  Fin.snoc (α := fun _ => Y.V) (fun s => (e (w s) i).2) y j

private def send (w : Fin k → A) (j : Fin (k+1)) (i : Fin n) : X.V × Y.V :=
  (outer e x w j i, inner e y w j i)

private theorem decode
    (he : ∀ a b, (∀ i, X.conf (e a i).1 (e b i).1 ∧ Y.conf (e a i).2 (e b i).2) → a = b)
    (a b : Fin k → A)
    (h : ∀ j i, (X.lex Y).conf (send e x y a j i) (send e x y b j i)) : a = b := by
  have step (j : Fin k)
      (hpast : ∀ i, outer e x a j.castSucc i = outer e x b j.castSucc i) : a j = b j := by
    apply he
    intro i
    constructor
    · have hnext : X.conf (outer e x a j.succ i) (outer e x b j.succ i) := by
        rcases (Graph.conf_lex (G := X) (H := Y) _ _).mp (h j.succ i) with hadj | ⟨heq,_⟩
        · exact .inr hadj
        · exact .inl heq
      simpa only [outer, Fin.cons_succ] using hnext
    · have hnow : Y.conf (inner e y a j.castSucc i) (inner e y b j.castSucc i) := by
        rcases (Graph.conf_lex (G := X) (H := Y) _ _).mp (h j.castSucc i) with hadj | ⟨_,hy⟩
        · exact False.elim (hadj.ne (hpast i))
        · exact hy
      simpa only [inner, Fin.snoc_castSucc] using hnow
  have past (j : Fin (k+1)) : ∀ i, outer e x a j i = outer e x b j i := by
    induction j using Fin.induction with
    | zero => intro i; simp only [outer, Fin.cons_zero]
    | succ j ih => intro i; simp only [outer, Fin.cons_succ, step j ih]
  exact funext fun j => step j (past j.castSucc)

end Delay

theorem delay_code {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V) (n k : ℕ) :
    ((X.strong Y).power n).alpha ^ k ≤ ((X.lex Y).power (n * (k + 1))).alpha := by
  obtain ⟨e,he⟩ := ((X.strong Y).power n).edgeless_alpha_le
  obtain ⟨x⟩ := hX
  obtain ⟨y⟩ := hY
  rw [(Graph.power_mul _ _ _).alpha_eq]
  let A := Fin k → Fin (((X.strong Y).power n).alpha)
  have hc : Fintype.card A ≤ (((X.lex Y).power n).power (k+1)).alpha := by
    refine Graph.card_le_alpha_of_code (fun a : A => Delay.send (X := X) (Y := Y) (n := n) e x y a) ?_
    intro a b hab
    apply Delay.decode (X := X) (Y := Y) (n := n) e x y _ a b
    · intro j i
      exact (Graph.conf_power (G := X.lex Y) (n := n) _ _).mp
        ((Graph.conf_power (G := (X.lex Y).power n) (n := k+1) _ _).mp hab j) i
    · intro s t hst
      exact (Graph.conf_edgeless _ _).mp (he s t
        ((Graph.conf_power (G := X.strong Y) (n := n) _ _).mpr
          (fun i => (Graph.conf_strong (G := X) (H := Y) _ _).mpr (hst i))))
  simpa [A, Fintype.card_fun] using hc

theorem delay_base {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V) :
    (X.strong Y).capacity = (X.lex Y).capacity := by
  refine le_antisymm ?_ (Graph.capacity_mono (X.lex_le_strong Y))
  have hL : Nonempty (X.lex Y).V := ⟨(hX.some, hY.some)⟩
  have hp := Graph.capacity_pos hL
  refine Graph.capacity_le_of_powers hp.le fun n _ => ?_
  by_contra! h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((X.lex Y).capacity ^ n)
    ((one_lt_div (pow_pos hp n)).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos (pow_pos hp n) k), ← pow_succ', ← pow_mul] at hk
  apply hk.not_ge
  exact le_trans (by exact_mod_cast delay_code hX hY n k :
    (((X.strong Y).power n).alpha : ℝ) ^ k ≤ ((X.lex Y).power (n * (k+1))).alpha)
    ((X.lex Y).alpha_power_le_capacity_pow _)

theorem regroup_delay (X Y Z : Graph) : (X.strong Z).lex Y ≼ (X.lex Y).strong Z := by
  refine ⟨fun p => ((p.1.1,p.2),p.1.2), ?_⟩
  rintro ⟨⟨x,z⟩,y⟩ ⟨⟨u,w⟩,v⟩ h
  obtain ⟨hl,hz⟩ := (Graph.conf_strong (G := X.lex Y) (H := Z) _ _).mp h
  apply (Graph.conf_lex (G := X.strong Z) (H := Y) _ _).mpr
  rcases (Graph.conf_lex (G := X) (H := Y) _ _).mp hl with hx | ⟨hx,hy⟩
  · left
    exact ((Graph.conf_strong (G := X) (H := Z) (x,z) (u,w)).mpr
      ⟨.inr hx,hz⟩).resolve_left (fun heq => hx.ne (congrArg (Prod.fst : X.V × Z.V → X.V) heq))
  · rcases (Graph.conf_strong (G := X) (H := Z) (x,z) (u,w)).mpr ⟨.inl hx,hz⟩ with heq | hadj
    · exact .inr ⟨heq,hy⟩
    · exact .inl hadj

theorem delay {X Y Z : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V) (hZ : Nonempty Z.V) :
    ((X.strong Y).strong Z).capacity = ((X.lex Y).strong Z).capacity := by
  have heq := (Graph.strong_assoc X Y Z).trans
    (((Graph.Equivalent.refl X).strong (Graph.strong_comm Y Z)).trans
      (Graph.strong_assoc X Z Y).symm)
  have hxz : Nonempty (X.strong Z).V := ⟨(hX.some,hZ.some)⟩
  exact le_antisymm ((heq.capacity_eq.trans (delay_base hxz hY)).le.trans
    (Graph.capacity_mono (regroup_delay X Y Z)))
    (Graph.capacity_mono ((X.lex_le_strong Y).strong_mono (.refl Z)))

end GraphSpectrum
