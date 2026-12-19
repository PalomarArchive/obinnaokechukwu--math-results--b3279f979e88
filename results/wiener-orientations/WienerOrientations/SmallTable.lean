module

public import WienerOrientations.SmallFormula

@[expose] public section

/-! Section 5: evaluate the four-bit table from the true graph distances. -/
namespace WienerOrientations.Small
noncomputable section
open Routes Finset
open scoped Classical

def nPairs (D : Digraph (Fin 4)) (n : ℕ) :=
  ∑ x, ∑ y, if distance D x y = n then 1 else 0

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def summary (D : Digraph (Fin 4)) : Row :=
  (nPairs D 1, nPairs D 2, nPairs D 3, phi D, excess (expand mini 8 D))

/-- Cyclic order; the six rows include the rotations omitted in print. -/
def printed (σ : Word) : Row :=
  match σ 0, σ 1, σ 2, σ 3 with
  | true,true,true,true => (4,4,4,12,3681)
  | false,true,true,true | true,false,true,true | true,true,false,true | true,true,true,false =>
    (4,2,0,18,3697)
  | false,false,true,true | true,false,false,true | true,true,false,false | false,true,true,false =>
    (4,1,0,24,4031)
  | false,true,false,true | true,false,true,false => (4,0,0,24,3981)
  | false,false,false,true | true,false,false,false | false,true,false,false | false,false,true,false =>
    (4,2,0,30,4465)
  | false,false,false,false => (4,4,4,20,4193)

private abbrev bitArc (σ : Word) (x y : Fin 4) : Prop :=
  (x+1=y ∧ σ x = true) ∨ (y+1=x ∧ σ y = false)

private def delta (σ : Word) (x y : Fin 4) : ℕ :=
  if x=y then 0 else
  if bitArc σ x y then 1 else
  if ∃ z, bitArc σ x z ∧ bitArc σ z y then 2 else
  if ∃ z w, bitArc σ x z ∧ bitArc σ z w ∧ bitArc σ w y then 3 else 0

private theorem delta_spec (σ : Word) (x y : Fin 4) :
    distance (directed σ) x y = delta σ x y := by
  let R := reachesIn (directed σ) x y
  let d := distance (directed σ) x y
  have h0 : R 0 ↔ x = y := Iff.rfl
  have h1 : R 1 ↔ bitArc σ x y := by simp [R,reachesIn,directed,bitArc]
  have h2 : R 2 ↔ ∃ z, bitArc σ x z ∧ bitArc σ z y := by simp [R,reachesIn,directed,bitArc]
  have h3 : R 3 ↔ ∃ z w, bitArc σ x z ∧ bitArc σ z w ∧ bitArc σ w y := by
    simp [R,reachesIn,directed,bitArc]
  have hlt : d < 4 := by simpa [d] using distance_lt_card (directed σ) x y
  have lo (n : ℕ) (h : R n) : d ≤ n := Nat.sInf_le (s := {n | R n}) h
  have short (n : ℕ) (h : R n) : R d := distance_attained ⟨n,h⟩
  have hbound : d ≠ 0 → R d := by
    intro hd
    by_contra hh
    exact hd (distance_eq_zero_iff.mpr (.inr (fun ⟨n,hn⟩ => hh (short n hn))))
  change d = _
  unfold delta
  by_cases e0 : x = y
  · exact (Nat.eq_zero_of_le_zero (lo 0 (h0.mpr e0))).trans (ite_eq_left e0).symm
  rw [ite_eq_right e0]
  by_cases e1 : R 1
  · rw [ite_eq_left (h1.mp e1)]
    have a := lo 1 e1
    have b := short 1 e1
    by_contra! h
    have : d = 0 := by omega
    rw [this] at b
    exact e0 (h0.mp b)
  rw [ite_eq_right (mt h1.mpr e1)]
  by_cases e2 : R 2
  · rw [ite_eq_left (h2.mp e2)]
    have a := lo 2 e2
    have b := short 2 e2
    by_contra! h
    rcases (show d = 0 ∨ d = 1 by omega) with he|he <;> rw [he] at b
    · exact e0 (h0.mp b)
    · exact e1 b
  rw [ite_eq_right (mt h2.mpr e2)]
  by_cases e3 : R 3
  · rw [ite_eq_left (h3.mp e3)]
    have b := short 3 e3
    by_contra! h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with he|he|he <;> rw [he] at b
    · exact e0 (h0.mp b)
    · exact e1 b
    · exact e2 b
  rw [ite_eq_right (mt h3.mpr e3)]
  by_contra! h
  have b := hbound h
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with he|he|he <;> rw [he] at b
  · exact e1 b
  · exact e2 b
  · exact e3 b

private def readRow (σ : Word) : Row :=
  let d := delta σ
  let c := fun n : ℕ => ∑ x, ∑ y, if d x y = n then 1 else 0
  let W := ∑ x, ∑ y, d x y
  let ρ := ∑ x, ∑ y, if d x y = 0 then 0 else 1
  let Φ := ∑ e, if d e (e+1) = 0 then 9 else min 9 (1+d e (e+1)+1)
  (c 1,c 2,c 3,Φ,77 + 280*8 + (W-4) + 2*8*(W+ρ) + 8^2*Φ)

private def four (a b c d : Bool) : Word := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private theorem as_four (σ : Word) : σ = four (σ 0) (σ 1) (σ 2) (σ 3) := by
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl

set_option maxHeartbeats 1000000 in
private theorem computed : ∀ a b c d : Bool, readRow (four a b c d) = printed (four a b c d) := by
  decide +kernel

private theorem read_spec (σ : Word) : summary (directed σ) = readRow σ := by
  unfold summary
  rw [small_formula 8 (directed_orients σ)]
  have hc (e : Fin 4) :
      cost mini (directed σ) e =
        if delta σ e (e+1) = 0 then 9 else min 9 (1+delta σ e (e+1)+1) := by
    have ha : a mini e = 1 := by simp [a,leftBend,mini]
    have hb : b mini e = 1 := by simp [b,rightBend,mini]
    unfold cost
    rw [delta_spec,ha,hb]
    rfl
  simp only [nPairs,wiener,reachableCount,phi,hc,delta_spec]
  rfl

theorem table (σ : Word) : summary (directed σ) = printed σ := by
  rw [read_spec, as_four σ]
  exact computed _ _ _ _

private theorem extract_cell {a b c d e : ℕ} {r : Row} (h : (a,b,c,d,e) = r) :
    e = r.2.2.2.2 := by rw [← h]

private theorem last_cell (σ : Word) :
    excess (expand mini 8 (directed σ)) = (printed σ).2.2.2.2 :=
  by
    have h := table σ
    unfold summary at h
    exact extract_cell h

theorem small_clock : excess (expand mini 8 clock) = 3681 := by
  rw [clock_ones,last_cell]
  rfl

private theorem unique_printed : ∀ a b c d : Bool,
    (a = true ∧ b = true ∧ c = true ∧ d = true) ∨
      3697 ≤ (printed (four a b c d)).2.2.2.2 := by
  decide +kernel

theorem small_gap {D : Digraph (Fin 4)} (hD : Orients C4 D) (hne : D ≠ clock) :
    3697 ≤ excess (expand mini 8 D) := by
  obtain ⟨σ,rfl⟩ := all_words hD
  rw [last_cell,as_four σ]
  refine (unique_printed _ _ _ _).resolve_left ?_
  rintro ⟨ha,hb,hc,hd⟩
  apply hne
  rw [as_four σ,ha,hb,hc,hd,clock_ones]
  congr 1
  funext i
  simp [four]

end
end WienerOrientations.Small
