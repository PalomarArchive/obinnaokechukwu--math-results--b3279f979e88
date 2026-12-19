module

public import WienerOrientations.Complexity

@[expose] public section

/-! Corollary 6.2: numeric, finite edge-list reduction from simple unweighted Max Cut.
The graph in the input is a specification: the emitter reads only the counts, the
two endpoints of each indexed edge and the target. No optimizer is invoked. -/
namespace WienerOrientations
namespace Encoding
variable {n m s : ℕ} {H : SimpleGraph (Fin n)}

/-- Numbered labels retain isolated vertices. Row a occupies its own interval of
s−1 internal vertices after all original vertices. -/
def size (n m s : ℕ) := n + m*(s-1)
abbrev Vertex (n m s : ℕ) := Fin (size n m s)
abbrev Row (n m s : ℕ) := Vertex n m s × Vertex n m s

def slot (n : ℕ) (a : Fin m) (s : ℕ) (i : Fin (s-1)) : Vertex n m s :=
  ⟨n + (a.val*(s-1) + i.val), by
    have h := Nat.mul_le_mul_right (s-1) a.isLt
    rw [Nat.succ_mul] at h
    unfold size
    omega⟩

def old (m s : ℕ) (x : Fin n) : Vertex n m s :=
  ⟨x.val, by unfold size; omega⟩

def point (e : EdgeNames H (Fin m)) (s : ℕ) (a : Fin m) (i : ℕ) : Vertex n m s :=
  if hz : i = 0 then old m s (e.left a) else
  if h : i < s then slot n a s ⟨i-1, by omega⟩ else old m s (e.right a)

/-- One pass over the original edge array with a fixed-size inner loop.
Only two endpoint evaluations and one pair emission per iteration. -/
def emit (e : EdgeNames H (Fin m)) (s : ℕ) : List (Row n m s) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange s).map fun i : Fin s => (point e s a i.val, point e s a (i.val+1))

def readGraph (rows : List (Row n m s)) : SimpleGraph (Vertex n m s) :=
  SimpleGraph.fromEdgeSet {z | ∃ r ∈ rows, s(r.1,r.2) = z}

def target (s : ℕ) (k : Fin (m+1)) := s*m + 2*(m-k.val)
def lengthFor (g : ℕ) := 2*g+1

theorem emit_length (e : EdgeNames H (Fin m)) (s : ℕ) :
    (emit e s).length = m*s := by
  simp [emit, List.length_flatMap, List.map_const', List.sum_replicate]

theorem mem_emit (e : EdgeNames H (Fin m)) (s : ℕ) (r : Row n m s) :
    r ∈ emit e s ↔ ∃ a i, i < s ∧ (point e s a i, point e s a (i+1)) = r := by
  simp only [emit, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨a,i,hi⟩; exact ⟨a,i.val,i.isLt,hi⟩
  · rintro ⟨a,i,hi,h⟩; exact ⟨a,⟨i,hi⟩,h⟩

private theorem inner {i : ℕ} (e : EdgeNames H (Fin m)) (a : Fin m) (hi : 0 < i) (hi' : i < s) :
    point e s a i = slot n a s ⟨i-1, by omega⟩ := by
  simp [point, hi.ne', hi']

private theorem slot_old_ne (n : ℕ) {a : Fin m} {i : Fin (s-1)} {x : Fin n} :
    slot n a s i ≠ old m s x := by
  intro h
  have he := congrArg Fin.val h
  simp only [slot, old] at he
  omega

private theorem slot_unique {a b : Fin m} {i j : Fin (s-1)}
    (h : slot n a s i = slot n b s j) : a = b ∧ i = j := by
  have he := congrArg Fin.val h
  simp only [slot] at he
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · have := Nat.mul_le_mul_right (s-1) hlt
    rw [Nat.succ_mul] at this
    omega
  · have hab := Fin.ext heq
    subst b
    exact ⟨rfl, Fin.ext (by omega)⟩
  · have := Nat.mul_le_mul_right (s-1) hgt
    rw [Nat.succ_mul] at this
    omega

private theorem next_ne (e : EdgeNames H (Fin m)) (hs : 3 ≤ s)
    (a : Fin m) (i : ℕ) (hi : i < s) :
    point e s a i ≠ point e s a (i+1) := by
  by_cases hz : i = 0
  · subst i
    rw [inner e a (by decide : 0 < 0+1) (by omega)]
    exact (slot_old_ne _).symm
  rw [inner e a (by omega) hi]
  by_cases hn : i+1 < s
  · rw [inner e a (Nat.succ_pos _) hn]
    intro h
    have := congrArg Fin.val (slot_unique h).2
    change i-1 = i+1-1 at this
    omega
  · have last : point e s a (i+1) = old m s (e.right a) := by simp [point,hn]
    rw [last]
    exact slot_old_ne _

private theorem rows_exact (e : EdgeNames H (Fin m)) (hs : 3 ≤ s) (x y : Vertex n m s) :
    (readGraph (emit e s)).Adj x y ↔ ∃ a i, i < s ∧
      ((point e s a i = x ∧ point e s a (i+1) = y) ∨
       (point e s a i = y ∧ point e s a (i+1) = x)) := by
  rw [readGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨r,hr,he⟩,_⟩
    obtain ⟨a,i,hi,rfl⟩ := (mem_emit e s r).mp hr
    exact ⟨a,i,hi,Sym2.eq_iff.mp he⟩
  · rintro ⟨a,i,hi,h⟩
    refine ⟨⟨_, (mem_emit e s _).mpr ⟨a,i,hi,rfl⟩, Sym2.eq_iff.mpr h⟩,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact next_ne e hs a i hi
    · exact (next_ne e hs a i hi).symm

theorem emitted_subdivision (e : EdgeNames H (Fin m)) (hs : 3 ≤ s) :
    ∃ p : Subdivision e (fun _ => s) (readGraph (emit e s)),
      (∀ x, p.old x = old m s x) ∧ ∀ a i, p.step a i = point e s a i := by
  refine ⟨⟨⟨old m s, fun _ _ h => Fin.ext (congrArg (@Fin.val (size n m s)) h)⟩, point e s,
    ?_, ?_, ?_, ?_, ?_, rows_exact e hs⟩, fun _ => rfl, fun _ _ => rfl⟩
  · exact fun _ => rfl
  · intro a
    simp [point, show s ≠ 0 by omega]
    rfl
  · intro a i h0 hi x
    rw [inner e a h0 hi]
    exact slot_old_ne _
  · intro a i b j h0 hi g0 hj he
    rw [inner e a h0 hi, inner e b g0 hj] at he
    obtain ⟨hab,hij⟩ := slot_unique he
    have := congrArg Fin.val hij
    change i-1 = j-1 at this
    exact ⟨hab, by omega⟩
  · intro x
    by_cases hx : x.val < n
    · exact .inl ⟨⟨x.val,hx⟩, rfl⟩
    have hp : 0 < s-1 := by omega
    have hle : x.val-n < m*(s-1) := by have := x.isLt; unfold size at this; omega
    let a : Fin m := ⟨(x.val-n)/(s-1), (Nat.div_lt_iff_lt_mul hp).mpr hle⟩
    let i := (x.val-n)%(s-1)
    have hi : i < s-1 := Nat.mod_lt _ hp
    refine .inr ⟨a,i+1,Nat.succ_pos _,by omega,?_⟩
    rw [inner e a (Nat.succ_pos _) (by omega)]
    apply Fin.ext
    simp only [slot, a, Nat.succ_sub_one, i, Nat.mul_comm _ (s-1), Nat.div_add_mod]
    omega

/-- For fixed s the listed vertices, endpoint labels and target magnitude are
bounded linearly in the input counts. In particular this also bounds the two
endpoint evaluations per emitted row and includes an empty-edge input. -/
theorem output_bound (e : EdgeNames H (Fin m)) (s : ℕ) (k : Fin (m+1)) :
    size n m s + 2*(emit e s).length + target s k ≤ (4*s+3)*(n+m+1) := by
  rw [emit_length, size, target, Nat.mul_comm m s]
  have h := Nat.mul_le_mul_left m (Nat.sub_le s 1)
  rw [Nat.mul_comm m s] at h
  have h' := Nat.mul_le_mul_left s (show m ≤ n+m+1 by omega)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem reduction (e : EdgeNames H (Fin m)) (g : ℕ) (hg : 3 ≤ g) (k : Fin (m+1)) :
    let s := lengthFor g
    let G := readGraph (emit e s)
    G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧
    (minimum G ≤ target s k ↔ k.val ≤ maxCut e) ∧
    Fintype.card (Vertex n m s) = n + m*(s-1) ∧
    edgeCount G = (emit e s).length ∧
    size n m s + 2*(emit e s).length + target s k ≤ (4*s+3)*(n+m+1) := by
  have hs : 3 ≤ lengthFor g := by unfold lengthFor; omega
  obtain ⟨p,_,_⟩ := emitted_subdivision e hs
  have hd := cut_decision e g (lengthFor g) hg hs
    (by rw [Nat.odd_iff]; unfold lengthFor; omega)
    (by unfold lengthFor; omega) _ p (k.val : ℤ)
  refine ⟨hd.1, hd.2.1, ?_, Fintype.card_fin _, ?_, output_bound e _ k⟩
  · have hk : k.val ≤ m := by omega
    have := hd.2.2
    rw [Fintype.card_fin, ← Int.natCast_sub hk] at this
    unfold target
    exact_mod_cast this
  · rw [p.edge_count (fun _ => hs), emit_length, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

end Encoding
end WienerOrientations
