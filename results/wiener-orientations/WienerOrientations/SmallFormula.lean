module

public import WienerOrientations.FourCycle
public import WienerOrientations.Gap
public import WienerOrientations.RankedBase
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Section 5: the smaller base and its exact excess for every multiplicity M. -/
namespace WienerOrientations.Small
noncomputable section
open Routes Finset
open scoped Classical

theorem miniDistinct : ∀ e : Fin 4, e ≠ Fin.add e (@Fin.ofNat 4 miniFourNeZero 1) := of_decide_eq_true rfl

def mini : Plan (Fin 4) (Fin 4) where
  tail x := x
  head x := Fin.add x (@Fin.ofNat 4 miniFourNeZero 1)
  distinct := miniDistinct
  color _ := 0
  shortBase := true

def phi (D : Digraph (Fin 4)) := ∑ e, cost mini D e

private theorem noL (e : {e // leftBend mini e}) : False := by
  exact Bool.noConfusion e.property.1

private theorem noR (e : {e // rightBend mini e}) : False := by
  exact Bool.noConfusion e.property.1

local instance : IsEmpty {e // leftBend mini e} := ⟨noL⟩
local instance : IsEmpty {e // rightBend mini e} := ⟨noR⟩
local instance : IsEmpty (Fin (sinkCount mini)) := ⟨fun j => Fin.elim0 j⟩

theorem mini_count (M : ℕ) : Fintype.card (Vertex mini M) = 4 + 8*M + 8 := by
  have h : chain mini = 8 := rfl
  simp only [Vertex,End,Core,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_eq_zero]
  change _ + (_ + (_ + (0 + (0 + 0)))) = _
  omega

theorem mini_layers : pCount mini = 10 := rfl

variable {M : ℕ} (D : Digraph (Fin 4))

private theorem rightStop (e : Fin 4) (i : Fin M) (y : Vertex mini M) (n : ℕ) :
    reachesIn (expand mini M D) (right e i) y n ↔ n = 0 ∧ right e i = y := by
  cases n with
  | zero => simp only [reachesIn,true_and]
  | succ n =>
    simp only [Nat.succ_ne_zero,false_and,iff_false]
    rintro ⟨_,a,_⟩
    cases a with
    | final j _ _ => exact Fin.elim0 j

private theorem old_chain (x : Fin 4) (i : Fin (chain mini)) (n : ℕ) :
    ¬ reachesIn (expand mini M D) (old x) (z i) n := by
  induction n generalizing x with
  | zero => simp [reachesIn,old,z]
  | succ n ih =>
    rintro ⟨w,a,r⟩
    cases a with
    | internal _ => exact ih _ r
    | leave j _ => simp [rightStop,right,z] at r
    | leaveH e => exact noR e
    | final j _ _ => exact Fin.elim0 j

private theorem chain_old (i : Fin (chain mini)) (x : Fin 4) (n : ℕ) :
    ¬ reachesIn (expand mini M D) (z i) (old x) n := by
  induction n generalizing i with
  | zero => simp [reachesIn,old,z]
  | succ n ih =>
    rintro ⟨w,a,r⟩
    cases a with
    | next _ => exact ih _ r
    | finish _ _ => simp [rightStop,right,old] at r
    | final j _ _ => exact Fin.elim0 j

private theorem in_chain (i j : Fin (chain mini)) (n : ℕ) :
    reachesIn (expand mini M D) (z i) (z j) n ↔ i.val + n = j.val := by
  induction n generalizing i with
  | zero => simp [reachesIn,z,Fin.ext_iff]
  | succ n ih =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | next h => have := (ih _).mp r; omega
      | finish _ _ => simp [rightStop,right,z] at r
      | final j _ _ => exact Fin.elim0 j
    · intro h
      let k : Fin (chain mini) := ⟨i.val+1,by omega⟩
      exact ⟨z k,Arc.next rfl,(ih k).mpr (by dsimp [k];omega)⟩

private theorem to_chain (e : Fin 4) (u : Fin M) (j : Fin (chain mini)) (n : ℕ) :
    reachesIn (expand mini M D) (left e u) (z j) n ↔ 0+n = j.val+1 := by
  cases n with
  | zero => simp [reachesIn,left,z]
  | succ n =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | cross _ _ _ => simp [rightStop,right,z] at r
      | enter _ _ => exact (old_chain D _ _ _ r).elim
      | enterB e _ => exact (noL e).elim
      | start _ _ =>
        have := (in_chain D _ _ _).mp r
        simp [first] at this
        omega
      | final i _ _ => exact Fin.elim0 i
    · intro h
      exact ⟨_,Arc.start e u,(in_chain D _ _ _).mpr (by dsimp [first];omega)⟩

private theorem from_chain (i : Fin (chain mini)) (e : Fin 4) (u : Fin M) (n : ℕ) :
    reachesIn (expand mini M D) (z i) (right e u) n ↔ i.val + n = 8 := by
  have hc : chain mini = 8 := rfl
  induction n generalizing i with
  | zero => simp [reachesIn,z,right]; omega
  | succ n ih =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | next h => have := (ih _).mp r; omega
      | finish f v =>
        have := ((rightStop D f v _ _).mp r).1
        dsimp [last]
        omega
      | final j _ _ => exact Fin.elim0 j
    · intro h
      by_cases hi : i.val + 1 < chain mini
      · let k : Fin (chain mini) := ⟨i.val+1,hi⟩
        exact ⟨z k,Arc.next rfl,(ih k).mpr (by dsimp [k];omega)⟩
      · have hn : n = 0 := by omega
        have he : i = last mini := Fin.ext (by dsimp [last];omega)
        subst n i
        exact ⟨_,Arc.finish e u,rfl⟩

private theorem to_old (e : Fin 4) (u : Fin M) (x : Fin 4) (n : ℕ) :
    reachesIn (expand mini M D) (left e u) (old x) n ↔
      ∃ k, reachesIn D e x k ∧ n = k+1 := by
  cases n with
  | zero => simp [reachesIn,left,old]
  | succ n =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | cross _ _ _ => simp [rightStop,right,old] at r
      | enter _ _ => exact ⟨n,(old_walk mini M D _ _ _).mp r,rfl⟩
      | enterB f _ => exact (noL f).elim
      | start _ _ => exact (chain_old D _ _ _ r).elim
      | final j _ _ => exact Fin.elim0 j
    · rintro ⟨k,hk,h⟩
      have := Nat.succ.inj h
      subst n
      exact ⟨_,Arc.enter u (fun h => Bool.noConfusion h.1),(old_walk mini M D _ _ _).mpr hk⟩

private theorem from_old (x e : Fin 4) (u : Fin M) (n : ℕ) :
    reachesIn (expand mini M D) (old x) (right e u) n ↔
      ∃ k, reachesIn D x (e+1) k ∧ n = k+1 := by
  induction n generalizing x with
  | zero => simp [reachesIn,right,old]
  | succ n ih =>
    constructor
    · rintro ⟨w,a,r⟩
      cases a with
      | internal h =>
        obtain ⟨k,hk,he⟩ := (ih _).mp r
        exact ⟨k+1,⟨_,h,hk⟩,by omega⟩
      | @leave f v _ =>
        obtain ⟨rfl,he⟩ := (rightStop D f v _ _).mp r
        simp [right] at he
        rw [he.1]
        exact ⟨0,rfl,rfl⟩
      | leaveH f => exact (noR f).elim
      | final j _ _ => exact Fin.elim0 j
    · rintro ⟨_|k,hk,he⟩
      · change x = e+1 at hk
        have h : n=0 := by omega
        subst n x
        exact ⟨_,Arc.leave u (fun h => Bool.noConfusion h.1),rfl⟩
      · obtain ⟨y,h,r⟩ := hk
        exact ⟨_,Arc.internal h,(ih y).mpr ⟨k,r,by omega⟩⟩

/-- A directed segment with no detours contributes its index difference.
Truncated subtraction is zero exactly when the target lies upstream. -/
private theorem straight {x y : Vertex mini M} {i j : ℕ}
    (hw : ∀ n, reachesIn (expand mini M D) x y n ↔ i+n=j) :
    distance (expand mini M D) x y = j-i := by
  by_cases h : i ≤ j
  · have r := (hw (j-i)).mpr (by omega)
    have := (hw _).mp (distance_attained ⟨_,r⟩)
    omega
  · rw [distance_eq_zero_iff.mpr (.inr (by
      rintro ⟨n,hn⟩
      have := (hw n).mp hn
      omega))]
    omega

private def charge (d : ℕ) := if 2 ≤ d then d else 0
private def bumped (d : ℕ) := d + if d = 0 then 0 else 1

/-- When the arms are direct, exactly the old positive distances get a
surcharge of one. A zero-length old walk becomes an edge, hence costs no
excess; lack of a walk remains lack of a walk. -/
private theorem arm {x y : Vertex mini M} {i j : Fin 4}
    (hw : ∀ n, reachesIn (expand mini M D) x y n ↔ ∃ k, reachesIn D i j k ∧ n = k+1) :
    contribution mini M D x y = bumped (distance D i j) := by
  by_cases h : ∃ n, reachesIn D i j n
  · have r := (hw _).mpr ⟨_,distance_attained h,rfl⟩
    have lo : distance (expand mini M D) x y ≤ distance D i j + 1 :=
      Nat.sInf_le (s := {n | reachesIn (expand mini M D) x y n}) r
    obtain ⟨k,hk,he⟩ := (hw _).mp (distance_attained ⟨_,r⟩)
    have hi : distance D i j ≤ k := Nat.sInf_le (s := {n | reachesIn D i j n}) hk
    simp only [contribution,bumped]
    split_ifs <;> omega
  · have hr : ¬ ∃ n, reachesIn (expand mini M D) x y n := by
      rintro ⟨n,hn⟩
      obtain ⟨k,hk,_⟩ := (hw _).mp hn
      exact h ⟨k,hk⟩
    simp [contribution,bumped,distance_eq_zero_iff.mpr (.inr h),distance_eq_zero_iff.mpr (.inr hr)]

private theorem bumpSum :
    (∑ x, ∑ y, bumped (distance D x y)) = wiener D + reachableCount D := by
  simp only [bumped,wiener,reachableCount,sum_add_distrib]

private theorem remainder (M : ℕ) :
    residual mini M D =
      77 + 280*M + excess D + 2*M*(wiener D + reachableCount D) := by
  have Lold (e : Fin 4) (u : Fin M) (x : Fin 4) :
      contribution mini M D (left e u) (old x) = bumped (distance D e x) :=
    arm D (to_old D e u x)
  have Lz (e : Fin 4) (u : Fin M) (i : Fin (chain mini)) :
      contribution mini M D (left e u) (z i) = charge (i.val+1) := by
    unfold contribution
    rw [straight D (to_chain D e u i),Nat.sub_zero]
    rfl
  have R (e : Fin 4) (u : Fin M) (y : Vertex mini M) :
      contribution mini M D (right e u) y = 0 := by
    have h : distance (expand mini M D) (right e u) y = 0 := by
      rw [distance_eq_zero_iff]
      by_cases he : right e u = y
      · exact .inl he
      · exact .inr (fun ⟨n,hn⟩ => he ((rightStop D _ _ _ n).mp hn).2)
    simp [contribution,h]
  have L (x : Vertex mini M) (e : Fin 4) (u : Fin M) :
      contribution mini M D x (left e u) = 0 := by simp [contribution,left_zero]
  have oldR (x e : Fin 4) (u : Fin M) :
      contribution mini M D (old x) (right e u) = bumped (distance D x (e+1)) :=
    arm D (from_old D x e u)
  have zR (i : Fin (chain mini)) (e : Fin 4) (u : Fin M) :
      contribution mini M D (z i) (right e u) = charge (8-i.val) := by
    unfold contribution
    rw [straight D (from_chain D i e u)]
    rfl
  have OO (x y : Fin 4) : contribution mini M D (old x) (old y) = charge (distance D x y) := by
    unfold contribution
    rw [old_distance]
    rfl
  have Oz (x : Fin 4) (i : Fin (chain mini)) : contribution mini M D (old x) (z i) = 0 := by
    have h := (distance_eq_zero_iff (D:=expand mini M D) (x:=old x) (y:=z i)).mpr
      (.inr (fun ⟨n,hn⟩ => old_chain D x i n hn))
    simp [contribution,h]
  have zO (i : Fin (chain mini)) (x : Fin 4) : contribution mini M D (z i) (old x) = 0 := by
    have h := (distance_eq_zero_iff (D:=expand mini M D) (x:=z i) (y:=old x)).mpr
      (.inr (fun ⟨n,hn⟩ => chain_old D i x n hn))
    simp [contribution,h]
  have zz (i j : Fin (chain mini)) : contribution mini M D (z i) (z j) = charge (j.val-i.val) := by
    unfold contribution
    rw [straight D (in_chain D i j)]
    rfl
  have shift (x : Fin 4) :
      (∑ e : Fin 4, bumped (distance D x (e+1))) = ∑ y, bumped (distance D x y) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ (fun _ => rfl)
  have a : (∑ i : Fin (chain mini), charge (i.val+1)) = 35 := by decide +kernel
  have b : (∑ i : Fin (chain mini), charge (8-i.val)) = 35 := by decide +kernel
  have c : (∑ i : Fin (chain mini), ∑ j : Fin (chain mini), charge (j.val-i.val)) = 77 := by decide +kernel
  have old : (∑ x, ∑ y, charge (distance D x y)) = excess D := rfl
  simp only [residual,Fintype.sum_empty,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Lold,Lz,R,L,oldR,zR,OO,Oz,zO,zz,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,zero_add,add_zero,mul_zero]
  simp only [a,b,c,sum_add_distrib,← mul_sum,shift,old,bumpSum]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

private theorem four_edges : edgeCount C4 = 4 := by
  rw [← count_one clock_orients]
  have hh (x y : Fin 4) : distance clock x y = 1 ↔ x + 1 = y :=
    distance_eq_one_iff clock_orients
  simp [hh]

/-- Section 5 formula: no vertex averaging. The 4M inputs and 4M outputs are
indexed separately, and each matched rectangle has M² ordered pairs. -/
theorem small_formula (M : ℕ) {D : Digraph (Fin 4)} (hD : Orients C4 D) :
    excess (expand mini M D) =
      77 + 280*M + (wiener D - 4) + 2*M*(wiener D + reachableCount D) + M^2*phi D := by
  have he : wiener D - 4 = excess D := by rw [wiener_decomposition hD,four_edges,Nat.add_sub_cancel_left]
  rw [split_excess,remainder,he,phi]
  ring

end
end WienerOrientations.Small
