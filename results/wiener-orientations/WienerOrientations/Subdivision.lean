module

public import WienerOrientations.SubdivisionGeometry

@[expose] public section

/-! Odd subdivisions and maximum cuts, Theorem 6.1. -/
namespace WienerOrientations
open Finset
noncomputable section
namespace Subdivision

variable {V E W : Type*} {H : SimpleGraph V} {e : EdgeNames H E} {s : E → ℕ}
  {G : SimpleGraph W} (p : Subdivision e s G)

private theorem cycle_other {v : W} {c : G.Walk v v} (hc : c.IsCycle)
    {x y : W} (h : c.toSubgraph.Adj x y) :
    ∃ z, c.toSubgraph.Adj x z ∧ z ≠ y := by
  classical
  have hx := (c.mem_verts_toSubgraph).mp h.fst_mem
  have hr := hc.rotate hx
  have h₁ := (c.rotate x hx).toSubgraph_adj_snd hr.not_nil
  have h₂ := (c.rotate x hx).toSubgraph_adj_penultimate hr.not_nil
  rw [c.toSubgraph_rotate] at h₁ h₂
  by_cases he : (c.rotate x hx).snd = y
  · exact ⟨_, h₂.symm, (he ▸ hr.snd_ne_penultimate).symm⟩
  · exact ⟨_, h₁, he⟩

variable {v : W} {c : G.Walk v v}

/-- An interior vertex has exactly its two consecutive neighbors. In a cycle, one
incident edge is present if and only if the other is. -/
private theorem forced (hc : c.IsCycle) (a : E) {i : ℕ} (hi : i+1 < s a) :
    c.toSubgraph.Adj (p.step a i) (p.step a (i+1)) ↔
    c.toSubgraph.Adj (p.step a (i+1)) (p.step a (i+2)) := by
  constructor
  · intro h
    obtain ⟨z, hz, hn⟩ := cycle_other hc h.symm
    rcases p.inner_neighbors (Nat.succ_pos i) hi hz.adj_sub with he | he
    · exact (hn he).elim
    · exact he ▸ hz
  · intro h
    obtain ⟨z, hz, hn⟩ := cycle_other hc h
    rcases p.inner_neighbors (Nat.succ_pos i) hi hz.adj_sub with he | he
    · exact he ▸ hz.symm
    · exact (hn he).elim

private def active (c : G.Walk v v) (a : E) :=
  c.toSubgraph.Adj (p.step a 0) (p.step a 1)

/-- A cycle uses a replacement path either in its entirety or not at all. -/
private theorem all_steps (hc : c.IsCycle) (a : E) (i : ℕ) (hi : i < s a) :
    p.active c a ↔ c.toSubgraph.Adj (p.step a i) (p.step a (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (ih (by omega)).trans (p.forced hc a hi)

/-- A vertex of the original graph uses a second original edge on the cycle.
The witness is another path, not another name for the same endpoint pair. -/
private theorem other_path (hs : ∀ a, 3 ≤ s a) (hc : c.IsCycle)
    {a : E} (ha : p.active c a) {x : V} (hx : x = e.left a ∨ x = e.right a) :
    ∃ b, p.active c b ∧ b ≠ a ∧ (x = e.left b ∨ x = e.right b) := by
  have adj (b : E) (h : p.active c b) :
      (x = e.left b → c.toSubgraph.Adj (p.old x) (p.step b 1)) ∧
      (x = e.right b → c.toSubgraph.Adj (p.old x) (p.step b (s b - 1))) := by
    have hb := hs b
    constructor
    · intro he; rw [he, ← p.start]; exact h
    · intro he
      have ht := (p.all_steps hc b (s b - 1) (by omega)).mp h
      rw [Nat.sub_add_cancel (by omega), p.finish] at ht
      rw [he]; exact ht.symm
  have obtain_path (z : W) (hz : c.toSubgraph.Adj (p.old x) z) :
      ∃ b, p.active c b ∧
        ((x = e.left b ∧ z = p.step b 1) ∨
         (x = e.right b ∧ z = p.step b (s b - 1))) := by
    obtain ⟨b, hb⟩ := p.old_neighbors hz.adj_sub
    refine ⟨b, ?_, hb⟩
    rcases hb with ⟨he, he'⟩ | ⟨he, he'⟩
    · rw [he, ← p.start, he'] at hz; exact hz
    · have h := hs b
      apply (p.all_steps hc b (s b - 1) (by omega)).mpr
      rw [Nat.sub_add_cancel (by omega), p.finish, ← he, ← he']
      exact hz.symm
  have hz : ∃ y, c.toSubgraph.Adj (p.old x) y ∧
      ((x = e.left a ∧ y = p.step a 1) ∨
       (x = e.right a ∧ y = p.step a (s a - 1))) := by
    rcases hx with h | h
    · exact ⟨_, (adj a ha).1 h, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, (adj a ha).2 h, .inr ⟨h, rfl⟩⟩
  obtain ⟨y, hy, hy'⟩ := hz
  obtain ⟨z, hzy, hn⟩ := cycle_other hc hy
  obtain ⟨b, hb, hb'⟩ := obtain_path z hzy
  refine ⟨b, hb, ?_, hb'.imp And.left And.left⟩
  intro he
  subst b
  have := (e.adj a).ne
  rcases hy' with ⟨hl, h₁⟩ | ⟨hr, h₁⟩ <;> rcases hb' with ⟨hl', h₂⟩ | ⟨hr', h₂⟩
  · exact hn (h₂.trans h₁.symm)
  · exact this (hl.symm.trans hr')
  · exact this (hl'.symm.trans hr)
  · exact hn (h₂.trans h₁.symm)

private theorem three_paths (hs : ∀ a, 3 ≤ s a) (hc : c.IsCycle)
    (p : Subdivision e s G) :
    ∃ a b d, p.active c a ∧ p.active c b ∧ p.active c d ∧
      b ≠ a ∧ d ≠ a ∧ d ≠ b := by
  obtain ⟨a, i, hi, hi'⟩ := (p.edges _ _).mp (c.toSubgraph_adj_snd hc.not_nil).adj_sub
  have ha : p.active c a := by
    apply (p.all_steps hc a i hi).mpr
    rcases hi' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁, h₂]
    · exact c.toSubgraph_adj_snd hc.not_nil
    · exact (c.toSubgraph_adj_snd hc.not_nil).symm
  obtain ⟨b, hb, hba, hb'⟩ := p.other_path hs hc ha (.inl rfl)
  obtain ⟨d, hd, hda, hd'⟩ := p.other_path hs hc ha (.inr rfl)
  refine ⟨a, b, d, ha, hb, hd, hba, hda, ?_⟩
  intro hd
  subst d
  have ne := (e.adj a).ne
  rcases hb' with hl | hl <;> rcases hd' with hr | hr
  · exact ne (hl.trans hr.symm)
  · exact hba (e.unique a b (.inl ⟨hl,hr⟩)).symm
  · exact hba (e.unique a b (.inr ⟨hl,hr⟩)).symm
  · exact ne (hl.trans hr.symm)

/-- The girth bound works for variable lengths using only a common lower bound. -/
theorem cycle_bound {r : ℕ} (hr : 3 ≤ r) (hs : ∀ a, r ≤ s a)
    (p : Subdivision e s G) : ((3*r : ℕ) : ℕ∞) ≤ G.egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro v c hc
  apply ENat.natCast_le_natCast.mpr
  have hp : ∀ a, 3 ≤ s a := fun a => hr.trans (hs a)
  obtain ⟨a, b, d, ha, hb, hd, hba, hda, hdb⟩ := p.three_paths hp hc
  let T : Finset E := {d,b,a}
  have ht : T.card = 3 := by simp [T, hba, hda, hdb]
  let f (u : E × ℕ) := s(p.step u.1 u.2, p.step u.1 (u.2+1))
  calc
    3*r = (T ×ˢ range r).card := by simp [ht]
    _ ≤ c.edges.toFinset.card := by
      apply Finset.card_le_card_of_injOn f
      · rintro ⟨x, i⟩ hx
        obtain ⟨hx, hi⟩ := mem_product.mp hx
        have hxi : p.active c x := by
          simp only [T, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        apply List.mem_toFinset.mpr
        exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp
          ((p.all_steps hc x i ((mem_range.mp hi).trans_le (hs x))).mp hxi)
      · rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
        have hi := (mem_range.mp (mem_product.mp hxi).2).trans_le (hs x)
        have hj := (mem_range.mp (mem_product.mp hyj).2).trans_le (hs y)
        obtain ⟨rfl, rfl⟩ := p.same_edge hp hi hj he
        rfl
    _ ≤ c.edges.length := c.edges.toFinset_card_le
    _ = c.length := c.length_edges


open scoped Classical

private theorem path_unique {x y : W} {u w : G.Walk x y}
    (hg : (9 : ℕ∞) ≤ G.egirth) (hu : u.IsPath) (hw : w.IsPath)
    (hl : u.length + w.length < 9) : u = w := by
  by_contra h
  obtain ⟨_, _, _, c, hc, hlen⟩ := hu.exists_isCycle_length_le_add_of_ne hw h
  have c9 : 9 ≤ c.length := by exact_mod_cast hg.trans hc.egirth_le_length
  omega

private theorem two_step {x y z : W} {D : Digraph W} (hd : Orients G D)
    (hx : D.Adj x z) (hy : D.Adj z y) :
    ∃ w : G.Walk x y, w.IsPath ∧ w.length = 2 ∧ w.snd = z := by
  have hx' := (hd.support x z).mpr (.inl hx)
  have hy' := (hd.support z y).mpr (.inl hy)
  have hn : x ≠ y := by rintro rfl; exact hd.asymmetric hx hy
  refine ⟨.cons hx' (.cons hy' .nil), ?_, rfl, rfl⟩
  simp [SimpleGraph.Walk.isPath_def, hx'.ne, hy'.ne, hn]

/-- With girth at least nine there is at most one middle vertex for a given
ordered pair of ends, and the ends of a directed two-edge path are nonadjacent. -/
theorem two_step_ends {x y z : W} {D : Digraph W} (hg : (9 : ℕ∞) ≤ G.egirth)
    (hd : Orients G D) (hx : D.Adj x z) (hy : D.Adj z y) :
    ¬G.Adj x y ∧ ∀ t, D.Adj x t → D.Adj t y → t = z := by
  obtain ⟨u, hu, hl, he⟩ := two_step hd hx hy
  constructor
  · intro ha
    let q : G.Walk x y := .cons ha .nil
    have hq : q.IsPath := by simp [q, SimpleGraph.Walk.isPath_def, ha.ne]
    have hlq : q.length = 1 := rfl
    have := congrArg SimpleGraph.Walk.length (path_unique hg hu hq (by omega))
    omega
  · intro t ht ht'
    obtain ⟨w, hw, hl', he'⟩ := two_step hd ht ht'
    rw [← he', ← he, path_unique hg hw hu (by omega)]

def uncut [Fintype E] (e : EdgeNames H E) (b : V → Bool) : Finset E :=
  univ.filter fun a => b (e.left a) = b (e.right a)

theorem maxCut_le [Fintype V] [Fintype E] (e : EdgeNames H E) :
    maxCut e ≤ Fintype.card E := by
  exact Finset.sup_le fun _ _ => card_filter_le _ _

private theorem uncut_complement [Fintype E] (e : EdgeNames H E) (b : V → Bool) :
    (uncut e b).card + (univ.filter fun a => b (e.left a) ≠ b (e.right a)).card =
      Fintype.card E :=
  card_filter_add_card_filter_not _

theorem uncut_min [Fintype V] [Fintype E] (e : EdgeNames H E) (b : V → Bool) :
    Fintype.card E - maxCut e ≤ (uncut e b).card := by
  have hc : (univ.filter fun a => b (e.left a) ≠ b (e.right a)).card ≤ maxCut e :=
    Finset.le_sup (f := fun b : V → Bool => (univ.filter fun a => b (e.left a) ≠ b (e.right a)).card) (mem_univ b)
  have := uncut_complement e b
  omega

theorem uncut_attained [Fintype V] [Fintype E] (e : EdgeNames H E) :
    ∃ b, (uncut e b).card = Fintype.card E - maxCut e := by
  obtain ⟨b, _, h⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun c : V → Bool => (univ.filter fun a => c (e.left a) ≠ c (e.right a)).card)
  refine ⟨b, ?_⟩
  rw [maxCut, h]
  have := uncut_complement e b
  omega

/-- An alternating Boolean walk of odd length ends with the opposite label. -/
private theorem equal_neighbors (b : ℕ → Bool) {k : ℕ} (ho : Odd k)
    (he : b 0 = b k) : ∃ i, i < k ∧ b i = b (i+1) := by
  by_contra! hn
  have alt (i : ℕ) (hi : i ≤ k) : b i = if i % 2 = 0 then b 0 else !b 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Bool.eq_not_of_ne (hn i hi).symm, ih (by omega)]
      split_ifs <;> first | omega | simp
  have : k % 2 = 1 := Nat.odd_iff.mp ho
  have h := alt k le_rfl
  rw [this, ← he] at h
  cases hb : b 0 <;> simp [hb] at h

theorem uncut_mono [Fintype E] (hs : ∀ a, 3 ≤ s a) (ho : ∀ a, Odd (s a))
    (b : W → Bool) :
    (uncut e (b ∘ p.old)).card ≤ (uncut (p.edgeNames hs) b).card := by
  rw [uncut, uncut, card_filter, card_filter, Fintype.sum_sigma]
  apply sum_le_sum
  intro a _
  by_cases he : b (p.old (e.left a)) = b (p.old (e.right a))
  · obtain ⟨i, hi, hi'⟩ := equal_neighbors (fun i => b (p.step a i)) (ho a)
      (by rw [p.start, p.finish]; exact he)
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨i, hi⟩ : Fin (s a))))
    simp [Function.comp_apply, edgeNames, he, hi']
  · simp [Function.comp_apply, he]

/-- A true label means source. Ties go to source, as permitted in §6. -/
def arc (D : Digraph W) (x y : W) : ℕ := if D.Adj x y then 1 else 0
def indeg [Fintype W] (D : Digraph W) (v : W) := ∑ x, arc D x v
def outdeg [Fintype W] (D : Digraph W) (v : W) := ∑ y, arc D v y
def majority [Fintype W] (D : Digraph W) (v : W) := decide (indeg D v ≤ outdeg D v)

private theorem wrong_incidences [Fintype W] (D : Digraph W) (v : W) :
    (∑ y, if majority D v then 0 else arc D v y) +
    (∑ x, if majority D v then arc D x v else 0) = min (indeg D v) (outdeg D v) := by
  by_cases h : indeg D v ≤ outdeg D v
  · simp only [majority, decide_eq_true_eq, h, ite_true, sum_const_zero, zero_add, min_eq_left h]
    rfl
  · simp only [majority, decide_eq_true_eq, h, ite_false, sum_const_zero, add_zero,
      min_eq_right (le_of_not_ge h)]
    rfl


/-- An equally labeled edge supplies a distinct directed edge with exactly one
wrong incidence. The count is not an assumption on the concrete orientation. -/
theorem minority_bound [Fintype E] [Fintype W] (q : EdgeNames G E)
    (D : Digraph W) (hd : Orients G D) :
    (uncut q (majority D)).card ≤ ∑ v, min (indeg D v) (outdeg D v) := by
  let b := majority D
  let f (a : E) : W × W := if D.Adj (q.left a) (q.right a)
    then (q.left a, q.right a) else (q.right a, q.left a)
  let pairs := univ.filter fun r : W × W => D.Adj r.1 r.2 ∧ b r.1 = b r.2
  have name (a : E) : s((f a).1, (f a).2) = s(q.left a, q.right a) := by
    dsimp [f]
    split
    · rfl
    · exact Sym2.eq_swap
  have injective : Function.Injective f := by
    intro a a' ha
    apply q.unique
    apply Sym2.eq_iff.mp
    rw [← name a, ← name a', ha]
  have mapping : Set.MapsTo f ↑(uncut q b) ↑pairs := by
    intro a ha
    have he := (mem_filter.mp ha).2
    have h := (hd.support _ _).mp (q.adj a)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    dsimp [f]
    split
    · exact ⟨by assumption, he⟩
    · exact ⟨h.resolve_left (by assumption), he.symm⟩
  let out (x y : W) := if b x then 0 else arc D x y
  let inc (x y : W) := if b y then arc D x y else 0
  calc
    (uncut q b).card ≤ pairs.card := card_le_card_of_injOn f mapping injective.injOn
    _ ≤ ∑ x, ∑ y, (out x y + inc x y) := by
      rw [show pairs = _ from rfl, card_filter, Fintype.sum_prod_type]
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      change (if D.Adj x y ∧ b x = b y then (1 : ℕ) else 0) ≤ _
      split
      · next he =>
        simp only [out, inc, arc, he.1, he.2, ite_true]
        split <;> simp
      · exact Nat.zero_le _
    _ = ∑ v, min (indeg D v) (outdeg D v) := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := inc), ← sum_add_distrib]
      exact sum_congr rfl fun v _ => wrong_incidences D v

private theorem min_le_product (a b : ℕ) : min a b ≤ a*b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [h]
  · exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right a h)

/-- Count the directed two-edge walks by internal vertex, then by ordered ends.
A given pair is charged at most once and always at genuine distance two. -/
theorem charge_incidences [Fintype W] (hg : (9 : ℕ∞) ≤ G.egirth)
    (D : Digraph W) (hd : Orients G D) :
    2 * (∑ v, indeg D v * outdeg D v) ≤ excess D := by
  let two (x y z : W) := arc D x z * arc D z y
  have cc : (∑ v, indeg D v * outdeg D v) = ∑ x, ∑ y, ∑ z, two x y z := by
    unfold indeg outdeg
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [cc, mul_sum, excess]
  apply sum_le_sum; intro x _
  rw [mul_sum]
  apply sum_le_sum; intro y _
  by_cases hp : ∃ z, D.Adj x z ∧ D.Adj z y
  · obtain ⟨z, hx, hy⟩ := hp
    obtain ⟨hn, hu⟩ := two_step_ends hg hd hx hy
    rw [sum_eq_single z, distance_two hd hx hy hn]
    · simp [two, arc, hx, hy]
    · intro t _ ht
      by_cases he : D.Adj x t
      · have he' : ¬D.Adj t y := fun h => ht (hu t he h)
        simp [two, arc, he']
      · simp [two, arc, he]
    · simp
  · have hz (z : W) (_ : z ∈ (univ : Finset W)) : two x y z = 0 := by
      by_cases he : D.Adj x z
      · have he' : ¬D.Adj z y := fun h => hp ⟨z, he, h⟩
        simp [two, arc, he']
      · simp [two, arc, he]
    rw [sum_eq_zero hz, mul_zero]
    exact Nat.zero_le _

/-- Lower bound, including isolated vertices and the empty graph. -/
theorem charge [Fintype V] [Fintype E] [Fintype W] (p : Subdivision e s G)
    (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (D : Digraph W) (h : Orients G D) :
    2 * (Fintype.card E - maxCut e) ≤ excess D := by
  have hlo : ∀ a, 3 ≤ s a := fun a => (hs a).1
  have hg : (9 : ℕ∞) ≤ G.egirth := by
    exact_mod_cast p.cycle_bound (r := 3) le_rfl hlo
  apply le_trans _ (charge_incidences hg D h)
  apply Nat.mul_le_mul_left
  calc
    Fintype.card E - maxCut e ≤ (uncut e (majority D ∘ p.old)).card :=
      uncut_min e _
    _ ≤ (uncut (p.edgeNames hlo) (majority D)).card :=
      p.uncut_mono hlo (fun a => (hs a).2) _
    _ ≤ ∑ v, min (indeg D v) (outdeg D v) := minority_bound _ D h
    _ ≤ ∑ v, indeg D v * outdeg D v := sum_le_sum fun _ _ => min_le_product _ _


/-- Start according to the left endpoint. From the second edge onward work
backwards from the right endpoint. On an odd path this repeats precisely the
first sign when the endpoint labels agree. -/
def sign (e : EdgeNames H E) (b : V → Bool) (a : E) (i : ℕ) : Bool :=
  if i = 0 then b (e.left a)
  else if i % 2 = 0 then !b (e.right a) else b (e.right a)

theorem sign_last (e : EdgeNames H E) (b : V → Bool) (a : E)
    {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    sign e b a (k-1) = !b (e.right a) := by
  have := Nat.odd_iff.mp ho
  simp [sign, show k-1 ≠ 0 by omega, show (k-1) % 2 = 0 by omega]

theorem repeat_iff (e : EdgeNames H E) (b : V → Bool) (a : E) (i : ℕ) :
    sign e b a i = sign e b a (i+1) ↔ i = 0 ∧ b (e.left a) = b (e.right a) := by
  by_cases hz : i = 0
  · simp [sign, hz]
  · simp only [sign, hz, ite_false, Nat.succ_ne_zero, false_and]
    split_ifs <;> first | omega | cases b (e.right a) <;> simp

def direction (b : V → Bool) (a : E) (i : ℕ) : W × W :=
  if sign e b a i then (p.step a i, p.step a (i+1))
  else (p.step a (i+1), p.step a i)

def orient (b : V → Bool) : Digraph W where
  Adj x y := ∃ a i, i < s a ∧ p.direction b a i = (x,y)

private theorem direction_edge (b : V → Bool) (a : E) (i : ℕ) :
    s((p.direction b a i).1, (p.direction b a i).2) = s(p.step a i, p.step a (i+1)) := by
  unfold direction
  split
  · rfl
  · exact Sym2.eq_swap

theorem orient_valid (hs : ∀ a, 3 ≤ s a) (b : V → Bool) :
    Orients G (p.orient b) := by
  have sound (x y : W) (h : (p.orient b).Adj x y) : G.Adj x y := by
    obtain ⟨a, i, hi, he⟩ := h
    refine (p.edges x y).mpr ⟨a, i, hi, Sym2.eq_iff.mp ?_⟩
    rw [← p.direction_edge b, he]
  constructor
  · intro x y
    constructor
    · intro h
      obtain ⟨a, i, hi, he⟩ := (p.edges x y).mp h
      have eq := (p.direction_edge b a i).trans (Sym2.eq_iff.mpr he)
      rcases Sym2.eq_iff.mp eq with he | he
      · exact .inl ⟨a, i, hi, Prod.ext he.1 he.2⟩
      · exact .inr ⟨a, i, hi, Prod.ext he.1 he.2⟩
    · rintro (h|h)
      · exact sound x y h
      · exact (sound y x h).symm
  · intro x y h h'
    have hn := (sound x y h).ne
    obtain ⟨a, i, hi, he⟩ := h
    obtain ⟨a', j, hj, he'⟩ := h'
    have hsame : s(p.step a i, p.step a (i+1)) = s(p.step a' j, p.step a' (j+1)) := by
      rw [← p.direction_edge b, ← p.direction_edge b a', he, he']
      exact Sym2.eq_swap
    obtain ⟨rfl, rfl⟩ := p.same_edge hs hi hj hsame
    exact hn (congrArg Prod.fst (he.symm.trans he'))

theorem step_sign (hs : ∀ a, 3 ≤ s a) (b : V → Bool) (a : E) (i : ℕ) (hi : i < s a) :
    ((p.orient b).Adj (p.step a i) (p.step a (i+1)) ↔ sign e b a i = true) ∧
    ((p.orient b).Adj (p.step a (i+1)) (p.step a i) ↔ sign e b a i = false) := by
  have hd := p.orient_valid hs b
  cases he : sign e b a i
  · have h : (p.orient b).Adj (p.step a (i+1)) (p.step a i) :=
      ⟨a, i, hi, by simp [direction, he]⟩
    simp [h, hd.asymmetric h]
  · have h : (p.orient b).Adj (p.step a i) (p.step a (i+1)) :=
      ⟨a, i, hi, by simp [direction, he]⟩
    simp [h, hd.asymmetric h]

/-- The same original label controls every incident path, even when the vertex
occurs as the right endpoint of some names and as the left endpoint of others. -/
theorem old_pure (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool) {x : V} {y : W}
    (h : G.Adj (p.old x) y) :
    ((p.orient b).Adj (p.old x) y ↔ b x = true) ∧
    ((p.orient b).Adj y (p.old x) ↔ b x = false) := by
  have hlo := fun a => (hs a).1
  obtain ⟨a, ⟨hl, hy⟩ | ⟨hr, hy⟩⟩ := p.old_neighbors h
  · rw [hl, hy, ← p.start]
    exact p.step_sign hlo b a 0 (by have := hlo a; omega)
  · obtain ⟨ha, ho⟩ := hs a
    have hk := p.step_sign hlo b a (s a-1) (by omega)
    rw [Nat.sub_add_cancel (by omega), p.finish, sign_last e b a ha ho] at hk
    rw [hr, hy]
    simpa using And.symm hk

/-- Ordered ends of the unique two-step path on a path outside the cut. -/
def pair (b : V → Bool) (a : E) : W × W :=
  if b (e.left a) then (p.step a 0, p.step a 2) else (p.step a 2, p.step a 0)

theorem mixed (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool) {x z y : W}
    (hx : (p.orient b).Adj x z) (hy : (p.orient b).Adj z y) :
    ∃ a, b (e.left a) = b (e.right a) ∧ z = p.step a 1 ∧ p.pair b a = (x,y) := by
  have hlo := fun a => (hs a).1
  have hd := p.orient_valid hlo b
  have hx' := (hd.support z x).mpr (.inr hx)
  have hy' := (hd.support z y).mpr (.inl hy)
  have hn : x ≠ y := by rintro rfl; exact hd.asymmetric hx hy
  rcases p.vertices z with ⟨v, hv⟩ | ⟨a, i, hi, hi', hz⟩
  · subst z
    have h1 := (p.old_pure hs b hx').2.mp hx
    have h2 := (p.old_pure hs b hy').1.mp hy
    simp [h1] at h2
  · subst z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hprev := p.step_sign hlo b a j (by omega)
    have hnext := p.step_sign hlo b a (j+1) hi'
    rcases p.inner_neighbors hi hi' hx' with h₁ | h₁ <;>
      rcases p.inner_neighbors hi hi' hy' with h₂ | h₂
    · exact (hn (h₁.trans h₂.symm)).elim
    · subst x; subst y
      have hfirst := hprev.1.mp hx
      obtain ⟨rfl, he⟩ := (repeat_iff e b a j).mp (hfirst.trans (hnext.1.mp hy).symm)
      change b (e.left a) = true at hfirst
      exact ⟨a, he, rfl, by simp [pair, hfirst]⟩
    · subst x; subst y
      have hfirst := hprev.2.mp hy
      obtain ⟨rfl, he⟩ := (repeat_iff e b a j).mp (hfirst.trans (hnext.2.mp hx).symm)
      change b (e.left a) = false at hfirst
      exact ⟨a, he, rfl, by simp [pair, hfirst]⟩
    · exact (hn (h₁.trans h₂.symm)).elim

/-- No directed walk has three arcs. The two internal vertices of such a walk
would both be first internal vertices, and no two of those can be adjacent. -/
theorem no_three (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool) (x y : W) :
    ¬ reachesIn (p.orient b) x y 3 := by
  rintro ⟨z, hx, w, hz, u, hw, _⟩
  obtain ⟨a, _, rfl, _⟩ := p.mixed hs b hx hz
  obtain ⟨d, _, rfl, _⟩ := p.mixed hs b hz hw
  have ha := (hs a).1
  have hd := (hs d).1
  have hv := p.orient_valid (fun a => (hs a).1) b
  have hadj := (hv.support _ _).mpr (.inl hz)
  rcases p.inner_neighbors (by decide : 0 < 1) (by omega) hadj with h | h
  · change p.step d 1 = p.step a 0 at h
    rw [p.start] at h
    exact p.fresh d 1 (by decide) (by omega) _ h
  · have := (p.index_of_inner (by decide : 0 < 1) (by omega)
      (show 1+1 ≤ s a by omega) h).2
    omega


/-- The first three arcs rule excludes every longer walk, whether simple or not. -/
theorem no_long (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool)
    {x y : W} {n : ℕ} (hn : 3 ≤ n) : ¬ reachesIn (p.orient b) x y n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rintro ⟨u, h₁, v, h₂, w, h₃, _⟩
  exact p.no_three hs b x w ⟨u, h₁, v, h₂, w, h₃, rfl⟩

theorem pair_reached (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool)
    (a : E) (ha : b (e.left a) = b (e.right a)) :
    (p.orient b).Adj (p.pair b a).1 (p.step a 1) ∧
    (p.orient b).Adj (p.step a 1) (p.pair b a).2 := by
  have hlo := fun a => (hs a).1
  have h := hlo a
  have h0 := p.step_sign hlo b a 0 (by omega)
  have h1 := p.step_sign hlo b a 1 (by omega)
  cases hv : b (e.left a)
  · simp [pair, hv]
    exact ⟨h1.2.mpr (by simp [sign, ← ha, hv]), h0.2.mpr hv⟩
  · simp [pair, hv]
    exact ⟨h0.1.mpr hv, h1.1.mpr (by simp [sign, ← ha, hv])⟩

theorem pair_injective [Fintype E] (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) (b : V → Bool) :
    Set.InjOn (p.pair b) ↑(uncut e b) := by
  have hlo := fun a => (hs a).1
  have hg : (9 : ℕ∞) ≤ G.egirth := by exact_mod_cast p.cycle_bound (r := 3) le_rfl hlo
  intro a ha a' ha' he
  obtain ⟨h₁, h₂⟩ := p.pair_reached hs b a (mem_filter.mp ha).2
  obtain ⟨h₃, h₄⟩ := p.pair_reached hs b a' (mem_filter.mp ha').2
  rw [← he] at h₃ h₄
  have hm := (two_step_ends hg (p.orient_valid hlo b) h₁ h₂).2 _ h₃ h₄
  have := hlo a
  have := hlo a'
  exact (p.distinct a 1 a' 1 (by decide) (by omega) (by decide) (by omega) hm.symm).1

/-- The excess is exactly twice the number of uncut original edges for this
orientation, for *every* labeling, not merely for a maximizing cut. -/
theorem exact_excess [Fintype E] [Fintype W] (hs : ∀ a, 3 ≤ s a ∧ Odd (s a))
    (b : V → Bool) : excess (p.orient b) = 2 * (uncut e b).card := by
  let T := (uncut e b).image (p.pair b)
  have ht : T.card = (uncut e b).card := card_image_of_injOn (p.pair_injective hs b)
  have hg : (9 : ℕ∞) ≤ G.egirth := by
    exact_mod_cast p.cycle_bound (r := 3) le_rfl (fun a => (hs a).1)
  have hd := p.orient_valid (fun a => (hs a).1) b
  let D := p.orient b
  let val (r : W × W) := if 2 ≤ distance D r.1 r.2 then distance D r.1 r.2 else 0
  have hmem (r : W × W) (hr : r ∈ T) : val r = 2 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    obtain ⟨h₁, h₂⟩ := p.pair_reached hs b a (mem_filter.mp ha).2
    have he := distance_two hd h₁ h₂ (two_step_ends hg hd h₁ h₂).1
    simp [val, D, he]
  have hnot (r : W × W) (_ : r ∈ (univ : Finset (W × W))) (hr : r ∉ T) :
      val r = 0 := by
    obtain ⟨x,y⟩ := r
    by_cases h : 2 ≤ distance D x y
    · have hw : reachesIn D x y (distance D x y) :=
        Nat.sInf_mem (s := {n | reachesIn D x y n})
          (Nat.nonempty_of_pos_sInf (show 0 < distance D x y from by omega))
      have hn : ¬ 3 ≤ distance D x y := fun h => p.no_long hs b h hw
      rw [show distance D x y = 2 by omega] at hw
      obtain ⟨z, hx, u, hu, he⟩ := hw
      change u = y at he
      subst u
      obtain ⟨a, ha, _, hp⟩ := p.mixed hs b hx hu
      exact (hr (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, hp⟩)).elim
    · simp [val, h]
  calc
    excess D = ∑ r, val r := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ r ∈ T, val r := (sum_subset (subset_univ T) hnot).symm
    _ = 2 * (uncut e b).card := by
      rw [sum_eq_card_nsmul hmem, smul_eq_mul, ht, Nat.mul_comm]

theorem alternating [Fintype V] [Fintype E] [Fintype W] (p : Subdivision e s G)
    (hs : ∀ a, 3 ≤ s a ∧ Odd (s a)) :
    ∃ D, Orients G D ∧ (∀ x y, ¬ reachesIn D x y 3) ∧
      excess D ≤ 2 * (Fintype.card E - maxCut e) := by
  obtain ⟨b,hb⟩ := uncut_attained e
  exact ⟨p.orient b, p.orient_valid (fun a => (hs a).1) b, p.no_three hs b,
    by rw [p.exact_excess hs b, hb]⟩

end Subdivision

variable [Fintype V] [Fintype E] [Fintype W]

/-- Theorem 6.1, odd lengths allowed to vary from edge to edge. -/
theorem odd_subdivision {H : SimpleGraph V} (e : EdgeNames H E)
    (s : E → ℕ) (hs : ∀ a, 3 ≤ s a ∧ Odd (s a))
    (G : SimpleGraph W) (sub : Subdivision e s G) :
    minimum G = (∑ a, s a) + 2 * (Fintype.card E - maxCut e) := by
  have ec := sub.edge_count (fun a => (hs a).1)
  apply le_antisymm
  · obtain ⟨D, hd, _, hu⟩ := sub.alternating hs
    have le : minimum G ≤ wiener D :=
      Nat.sInf_le (s := {n | ∃ A, Orients G A ∧ wiener A = n}) ⟨D, hd, rfl⟩
    rw [wiener_decomposition hd, ec] at le
    exact le.trans (Nat.add_le_add_left hu _)
  · obtain ⟨D, hd, hm⟩ := minimum_attained G
    rw [← hm, wiener_decomposition hd, ec]
    exact Nat.add_le_add_left (sub.charge hs D hd) _

end
end WienerOrientations
