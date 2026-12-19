module

public import WienerOrientations.Paths
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets

@[expose] public section

/-! The common chain, private color corrections, and exact distances (Lemma 3.1).
With shortBase true we obtain the uncolored, eight-link variant from §5. -/
namespace WienerOrientations.Routes

noncomputable section
open scoped Classical
variable {V E : Type*}

structure Plan (V E : Type*) where
  tail : E → V
  head : E → V
  distinct : ∀ e, tail e ≠ head e
  color : V → ℕ
  shortBase : Bool

variable (P : Plan V E)

def leftBend (e : E) := P.shortBase = false ∧ P.color (P.tail e) = 0
def rightBend (e : E) := P.shortBase = false ∧ P.color (P.head e) = 1
def a (e : E) : ℕ := if leftBend P e then 2 else 1
def b (e : E) : ℕ := if rightBend P e then 2 else 1
def chain : ℕ := if P.shortBase then 8 else 6
def sinkCount : ℕ := if P.shortBase then 0 else 2
def first : Fin (chain P) := ⟨0,by unfold chain;split <;> decide⟩
def last : Fin (chain P) := ⟨chain P - 1,by unfold chain;split <;> decide⟩

abbrev End (E : Type*) (M : ℕ) := (E × Fin M) ⊕ (E × Fin M)
abbrev Core := V ⊕ Fin (chain P) ⊕ {e // leftBend P e} ⊕ {e // rightBend P e} ⊕ Fin (sinkCount P)
abbrev Vertex (M : ℕ) := End E M ⊕ Core P
variable {P} {M : ℕ}

@[match_pattern] abbrev left (e : E) (i : Fin M) : Vertex P M := .inl (.inl (e,i))
@[match_pattern] abbrev right (e : E) (i : Fin M) : Vertex P M := .inl (.inr (e,i))
@[match_pattern] abbrev old (x : V) : Vertex P M := .inr (.inl x)
@[match_pattern] abbrev z (i : Fin (chain P)) : Vertex P M := .inr (.inr (.inl i))
@[match_pattern] abbrev bendL (e : {e // leftBend P e}) : Vertex P M := .inr (.inr (.inr (.inl e)))
@[match_pattern] abbrev bendR (e : {e // rightBend P e}) : Vertex P M := .inr (.inr (.inr (.inr (.inl e))))
@[match_pattern] abbrev sink (i : Fin (sinkCount P)) : Vertex P M := .inr (.inr (.inr (.inr (.inr i))))

def hue : Vertex P M → ℕ
  | left _ _ => 0
  | right _ _ => 1
  | old x => P.color x
  | z i => (i.val+1)%2
  | bendL _ => 1
  | bendR _ => 0
  | sink i => i.val

inductive Arc (P : Plan V E) (M : ℕ) (D : Digraph V) : Vertex P M → Vertex P M → Prop where
  | internal {x y} : D.Adj x y → Arc P M D (old x) (old y)
  | cross {e f} (i j) : e ≠ f → Arc P M D (left e i) (right f j)
  | enter {e} (i) : ¬leftBend P e → Arc P M D (left e i) (old (P.tail e))
  | enterB (e : {e // leftBend P e}) (i) : Arc P M D (left e.val i) (bendL e)
  | enterH (e : {e // leftBend P e}) : Arc P M D (bendL e) (old (P.tail e.val))
  | leave {e} (i) : ¬rightBend P e → Arc P M D (old (P.head e)) (right e i)
  | leaveH (e : {e // rightBend P e}) : Arc P M D (old (P.head e.val)) (bendR e)
  | leaveB (e : {e // rightBend P e}) (i) : Arc P M D (bendR e) (right e.val i)
  | start (e i) : Arc P M D (left e i) (z (first P))
  | next {i j : Fin (chain P)} : i.val+1 = j.val → Arc P M D (z i) (z j)
  | finish (e i) : Arc P M D (z (last P)) (right e i)
  | final {x} (i : Fin (sinkCount P)) : (∀ j, x ≠ sink j) → hue x ≠ i.val → Arc P M D x (sink i)

def expand (P : Plan V E) (M : ℕ) (D : Digraph V) : Digraph (Vertex P M) where
  Adj := Arc P M D

variable (P M) (D : Digraph V)

private theorem sink_walk (i : Fin (sinkCount P)) (y : Vertex P M) (n : ℕ) :
    reachesIn (expand P M D) (sink i) y n ↔ n=0 ∧ sink i = y := by
  cases n with
  | zero => simp only [reachesIn,true_and]
  | succ n =>
    simp only [Nat.succ_ne_zero,false_and,iff_false]
    rintro ⟨w,a,_⟩
    cases a with
    | final _ h _ => exact h i rfl

private theorem right_walk (e : E) (i : Fin M) (y : Vertex P M) (n : ℕ) (hy : ∀ j, y ≠ sink j) :
    reachesIn (expand P M D) (right e i) y n ↔ n=0 ∧ right e i = y := by
  cases n with
  | zero => simp only [reachesIn,true_and]
  | succ n =>
    simp only [Nat.succ_ne_zero,false_and,iff_false]
    rintro ⟨w,a,r⟩
    cases a with
    | final j _ _ => exact hy j ((sink_walk P M D j y n).mp r).2.symm

private theorem bendR_old (e : {e // rightBend P e}) (x : V) (n : ℕ) :
    ¬reachesIn (expand P M D) (bendR e) (old x) n := by
  cases n with
  | zero => simp [reachesIn,bendR,old]
  | succ n =>
    rintro ⟨w,a,r⟩
    cases a with
    | leaveB _ i => simpa [right, old] using ((right_walk P M D e.val i (old x) n (by intro; simp [sink,old])).mp r).2
    | final j _ _ => simpa [sink,old] using ((sink_walk P M D j (old x) n).mp r).2

private theorem bendR_target (e : {e // rightBend P e}) (f : E) (i : Fin M) (n : ℕ) :
    reachesIn (expand P M D) (bendR e) (right f i) n ↔ e.val=f ∧ n=1 := by
  cases n with
  | zero => simp [reachesIn,bendR,right]
  | succ n =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | leaveB _ j =>
        obtain ⟨rfl,he⟩ := (right_walk P M D e.val j (right f i) n (by intro; simp [sink,right])).mp r
        simp [right] at he
        exact ⟨he.1,rfl⟩
      | final j _ _ => simp [sink_walk,sink,right] at r
    · rintro ⟨rfl,h⟩
      have hn : n=0 := by omega
      subst n
      exact ⟨_,Arc.leaveB _ i,rfl⟩

private theorem old_target (x : V) (e : E) (i : Fin M) (n : ℕ) :
    reachesIn (expand P M D) (old x) (right e i) n ↔
      ∃ k, reachesIn D x (P.head e) k ∧ n=k+b P e := by
  induction n generalizing x with
  | zero =>
    simp [reachesIn,old,right,b]
    split <;> omega
  | succ n ih =>
    constructor
    · rintro ⟨w,ha,r⟩
      cases ha with
      | internal h =>
        obtain ⟨k,hk,he⟩ := (ih _).mp r
        exact ⟨k+1,⟨_,h,hk⟩,by omega⟩
      | @leave f j h =>
        obtain ⟨h0,h1⟩ := (right_walk P M D f j (right e i) n (by intro; simp [sink,right])).mp r
        simp [right] at h1
        rw [← h1.1]
        exact ⟨0,rfl,by simp [b,h,h0]⟩
      | leaveH f =>
        obtain ⟨h0,h1⟩ := (bendR_target P M D f e i n).mp r
        rw [← h0]
        exact ⟨0,rfl,by simp [b,f.property,h1]⟩
      | final j _ _ => simp [sink_walk,sink,right] at r
    · rintro ⟨_|k,hk,he⟩
      · change x=P.head e at hk
        subst x
        by_cases h : rightBend P e
        · simp [b,h] at he
          subst n
          exact ⟨_,Arc.leaveH ⟨e,h⟩,_,Arc.leaveB _ i,rfl⟩
        · simp [b,h] at he
          subst n
          exact ⟨_,Arc.leave i h,rfl⟩
      · obtain ⟨y,h,hk⟩ := hk
        exact ⟨old y,Arc.internal h,(ih y).mpr ⟨k,hk,by omega⟩⟩

private theorem chain_target (u : Fin (chain P)) (e : E) (i : Fin M) (n : ℕ) :
    reachesIn (expand P M D) (z u) (right e i) n ↔ u.val+n=chain P := by
  induction n generalizing u with
  | zero => simp [reachesIn,z,right,u.isLt.ne]
  | succ n ih =>
    constructor
    · rintro ⟨w,ha,r⟩
      cases ha with
      | next huv =>
        have := (ih _).mp r
        omega
      | finish f j =>
        have := ((right_walk P M D f j (right e i) n (by intro; simp [sink,right])).mp r).1
        have hp : 0 < chain P := by unfold chain; split <;> decide
        dsimp [last]
        omega
      | final j _ _ => simp [sink_walk,sink,right] at r
    · intro h
      by_cases hu : u.val+1 < chain P
      · let v : Fin (chain P) := ⟨u.val+1,hu⟩
        exact ⟨z v, Arc.next rfl,(ih v).mpr (by dsimp [v];omega)⟩
      · have hn : n=0 := by omega
        have he : u=last P := Fin.ext (by dsimp [last];omega)
        subst n u
        exact ⟨_,Arc.finish e i,rfl⟩

private theorem bendL_target (e : {e // leftBend P e}) (f : E) (i : Fin M) (n : ℕ) :
    reachesIn (expand P M D) (bendL e) (right f i) n ↔
      ∃ k, reachesIn D (P.tail e.val) (P.head f) k ∧ n=k+b P f+1 := by
  cases n with
  | zero => simp [reachesIn,bendL,right]
  | succ n =>
    constructor
    · rintro ⟨w,ha,r⟩
      cases ha with
      | enterH _ =>
        obtain ⟨k,hk,he⟩ := (old_target P M D _ _ _ n).mp r
        exact ⟨k,hk,by omega⟩
      | final j _ _ => simp [sink_walk,sink,right] at r
    · rintro ⟨k,hk,he⟩
      exact ⟨_,Arc.enterH e,(old_target P M D _ _ _ n).mpr ⟨k,hk,by omega⟩⟩

theorem old_walk (x y : V) (n : ℕ) :
    reachesIn (expand P M D) (old x) (old y) n ↔ reachesIn D x y n := by
  induction n generalizing x with
  | zero => simp [reachesIn,old]
  | succ n ih =>
    constructor
    · rintro ⟨w,ha,r⟩
      cases ha with
      | internal h => exact ⟨_,h,(ih _).mp r⟩
      | @leave e j _ =>
        have h := ((right_walk P M D e j (old y) n (by intro; simp [sink,old])).mp r).2
        simp [right,old] at h
      | leaveH f => exact (bendR_old P M D f y n r).elim
      | final j _ _ => simp [sink_walk,sink,old] at r
    · rintro ⟨w,ha,r⟩
      exact ⟨old w,Arc.internal ha,(ih w).mpr r⟩

theorem old_distance (x y : V) :
    distance (expand P M D) (old x) (old y) = distance D x y := by
  unfold distance
  congr 1
  ext n
  exact old_walk P M D x y n

variable {M}

theorem matched_walk (e : E) (i j : Fin M) (n : ℕ) :
    reachesIn (expand P M D) (left e i) (right e j) n ↔
      n = chain P + 1 ∨ ∃ k, reachesIn D (P.tail e) (P.head e) k ∧ n = a P e + k + b P e := by
  cases n with
  | zero =>
    have h : 0 < a P e := by unfold a;split <;> decide
    simp [reachesIn,left,right]
    omega
  | succ n =>
    constructor
    · rintro ⟨w,ha,r⟩
      cases ha with
      | @cross _ f _ h hne =>
        have eq := ((right_walk P M D f h (right e j) n (by intro; simp [sink,right])).mp r).2
        simp [right] at eq
        exact (hne eq.1.symm).elim
      | enter _ h =>
        obtain ⟨k,hk,he⟩ := (old_target P M D _ _ _ n).mp r
        exact .inr ⟨k,hk,by rw [a,ite_eq_right h];omega⟩
      | enterB f _ =>
        obtain ⟨k,hk,he⟩ := (bendL_target P M D f _ _ n).mp r
        exact .inr ⟨k,hk,by rw [a,ite_eq_left f.property];omega⟩
      | start _ _ =>
        have eq := (chain_target P M D _ _ _ n).mp r
        exact .inl (by dsimp [first] at eq;omega)
      | final l _ _ => simp [sink_walk,sink,right] at r
    · rintro (h|⟨k,hk,he⟩)
      · exact ⟨_,Arc.start e i,(chain_target P M D _ _ _ n).mpr (by dsimp [first];omega)⟩
      · by_cases h : leftBend P e
        · rw [a,ite_eq_left h] at he
          exact ⟨_,Arc.enterB ⟨e,h⟩ i,(bendL_target P M D _ _ _ n).mpr ⟨k,hk,by omega⟩⟩
        · rw [a,ite_eq_right h] at he
          exact ⟨_,Arc.enter i h,(old_target P M D _ _ _ n).mpr ⟨k,hk,by omega⟩⟩

theorem matched_distance (e : E) (i j : Fin M) :
    distance (expand P M D) (left e i) (right e j) =
      if distance D (P.tail e) (P.head e) = 0 then chain P + 1
      else min (chain P + 1) (a P e + distance D (P.tail e) (P.head e) + b P e) := by
  let X := expand P M D
  let L := left (P:=P) e i
  let R := right (P:=P) e j
  have w : reachesIn X L R (chain P + 1) := (matched_walk P D e i j _).mpr (.inl rfl)
  have fixed : distance X L R ≤ chain P + 1 := Nat.sInf_le (s:={n | reachesIn X L R n}) w
  have least := (matched_walk P D e i j _).mp (distance_attained ⟨_,w⟩)
  split
  · rename_i h
    rcases least with h'|⟨k,hk,_⟩
    · exact h'
    · exact ((distance_eq_zero_iff.mp h).resolve_left (P.distinct e) ⟨k,hk⟩).elim
  · rename_i h
    have h' : ∃ k,reachesIn D (P.tail e) (P.head e) k := by
      by_contra no
      exact h (distance_eq_zero_iff.mpr (.inr no))
    apply le_antisymm
    · apply le_min fixed
      apply Nat.sInf_le (s:={n | reachesIn X L R n})
      exact (matched_walk P D e i j _).mpr (.inr ⟨_,distance_attained h',rfl⟩)
    · rcases least with H | ⟨k,hk,H⟩
      · exact (min_le_left _ _).trans H.ge
      · have hk' : distance D (P.tail e) (P.head e) ≤ k :=
          Nat.sInf_le (s:={n | reachesIn D (P.tail e) (P.head e) n}) hk
        rw [H]
        exact (min_le_right _ _).trans (by omega)

theorem unmatched_distance {e f : E} (hne : e ≠ f) (i j : Fin M) :
    distance (expand P M D) (left e i) (right f j) = 1 := by
  have hw : reachesIn (expand P M D) (left e i) (right f j) 1 :=
    ⟨_,Arc.cross i j hne,rfl⟩
  apply le_antisymm (Nat.sInf_le (s:={n | reachesIn _ _ _ n}) hw)
  apply Nat.pos_of_ne_zero
  intro h
  rcases distance_eq_zero_iff.mp h with h|h
  · simp [left,right] at h
  · exact h ⟨1,hw⟩

theorem left_zero (x : Vertex P M) (e : E) (i : Fin M) :
    distance (expand P M D) x (left e i) = 0 := by
  rw [distance_eq_zero_iff]
  by_cases hx : x = left e i
  · exact .inl hx
  right
  rintro ⟨n,h⟩
  induction n generalizing x with
  | zero => exact hx h
  | succ n ih =>
    obtain ⟨w,ha,r⟩ := h
    apply ih w _ r
    rintro rfl
    cases ha

theorem right_zero (e : E) (i : Fin M) (x : End E M) :
    distance (expand P M D) (right e i) (.inl x) = 0 := by
  rw [distance_eq_zero_iff]
  by_cases hx : right (P:=P) e i = (Sum.inl x : Vertex P M)
  · exact .inl hx
  right
  rintro ⟨n,h⟩
  exact hx ((right_walk P M D e i (.inl x) n (by intro; simp [sink])).mp h).2

theorem distance_bound [Fintype V] [Fintype E] (x y : Vertex P M) :
    distance (expand P M D) x y ≤ Fintype.card (Core P) + 1 := by
  classical
  by_cases h : ∃ n, reachesIn (expand P M D) x y n
  · obtain ⟨f,_,_,tr,inj⟩ := simple_shortest h
    let d := distance (expand P M D) x y
    let I := Finset.Ioc 0 d
    let Q : ℕ → Prop := fun i => ∃ e j, f i = right e j
    let S : Finset (Vertex P M) := Finset.univ.image Sum.inr
    have hs : S.card = Fintype.card (Core P) := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact Finset.card_univ
    have rq : (I.filter Q).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,e,u,hei⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,g,v,hej⟩ := Finset.mem_filter.mp hj
      have cut : ∀ a b, a < b → b ≤ d → Q a → Q b → False := by
        rintro a b hab hbd ⟨e,u,he⟩ ⟨g,v,hg⟩
        have r := tr.slice a (b-a) (show a+(b-a) ≤ d by omega)
        rw [Nat.add_sub_cancel' hab.le,he,hg] at r
        have := ((right_walk P M D e u (right g v) (b-a) (by intro; simp [sink,right])).mp r).1
        omega
      rcases lt_trichotomy i j with l|eq|l
      · exact (cut i j l (Finset.mem_Ioc.mp hj).2 ⟨_,_,hei⟩ ⟨_,_,hej⟩).elim
      · exact eq
      · exact (cut j i l (Finset.mem_Ioc.mp hi).2 ⟨_,_,hej⟩ ⟨_,_,hei⟩).elim
    have core : (I.filter fun i => ¬Q i).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        obtain ⟨hi,hq⟩ := Finset.mem_filter.mp hi
        obtain ⟨ip,ie⟩ := Finset.mem_Ioc.mp hi
        have prev := tr (i-1) (show i-1 < d by omega)
        rw [Nat.sub_add_cancel ip] at prev
        rcases hf : f i with (⟨e,j⟩|⟨e,j⟩)|w
        · rw [hf] at prev
          generalize f (i-1) = u at prev
          cases prev
        · exact (hq ⟨e,j,hf⟩).elim
        · exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
      · exact inj.mono (fun i hi => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).2)
    have decomp := Finset.card_filter_add_card_filter_not (s:=I) Q
    have cnt : I.card = d := by simp [I]
    change d ≤ _
    omega
  · rw [distance_eq_zero_iff.mpr (.inr h)]
    exact Nat.zero_le _

end
end WienerOrientations.Routes
