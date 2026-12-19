module

public import AdderBounds.Twin

@[expose] public section

/-! # Repeated decoding from base label and two totals -/

noncomputable section
open Finset
namespace AdderBounds.Graph.Config
variable {A C Y E V : Type} [DecidableEq A]

abbrev DualTable (A C Y : Type) := A → Bool → Bool → Bool → Bool → C → Y
abbrev Seen (A C : Type) := A × ℤ × ℤ × C

def Recovers (T : DualTable A C Y) (i j : A) (read : Y → Seen A C) :=
  (∀ a f g c, read (T a false false f g c) = (a,bitZ f,bitZ g,c)) ∧
  (∀ f g c, read (T i true false f g c) = (i,1+bitZ f,bitZ g,c)) ∧
  (∀ f g c, read (T j false true f g c) = (j,bitZ f,1+bitZ g,c))

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (g h : E → Edge V) (z s : V → ℤ) (i j : A)
abbrev DualInput (C : Type) := Twin g h {i} {j} × ↥(scores g z) × ↥(scores h s) × (E → C)
def leftBook (x : Twin g h {i} {j}) : FlagBook g {i} := ⟨x.1,x.2.1⟩
def rightBook (x : Twin g h {i} {j}) : FlagBook h {j} := ⟨x.1,x.2.2⟩
def dualOut (T : DualTable A C Y) (x : DualInput g h z s i j C) (e : E) :=
  T (x.1.1 e) (flags (leftBook g h i j x.1) e) (flags (rightBook g h i j x.1) e)
    (x.2.1.val e) (x.2.2.1.val e) (x.2.2.2 e)

private lemma together {T : DualTable A C Y} {read : Y → Seen A C} (hne : i ≠ j)
    (ht : Recovers T i j read) (x : DualInput g h z s i j C) (e : E) :
    read (dualOut g h z s i j T x e) =
      (x.1.1 e, bitZ (flags (leftBook g h i j x.1) e) + bitZ (x.2.1.val e),
        bitZ (flags (rightBook g h i j x.1) e) + bitZ (x.2.2.1.val e), x.2.2.2 e) := by
  have hl (hf : flags (leftBook g h i j x.1) e = true) : x.1.1 e = i :=
    mem_singleton.mp (flag_active _ _ hf)
  have hr (hf : flags (rightBook g h i j x.1) e = true) : x.1.1 e = j :=
    mem_singleton.mp (flag_active _ _ hf)
  unfold dualOut
  cases h₁ : flags (leftBook g h i j x.1) e <;> cases h₂ : flags (rightBook g h i j x.1) e
  · simp [ht.1,bitZ]
  · rw [hr h₂,ht.2.2]
    simp [bitZ]
  · rw [hl h₁,ht.2.1]
    simp [bitZ]
  · exact (hne ((hl h₁).symm.trans (hr h₂))).elim

private theorem recover_pair {x y : FlagBook g {i}} {f k : ↥(scores g z)} (ha : x.1 = y.1)
    (he : ∀ e, bitZ (flags x e) + bitZ (f.val e) = bitZ (flags y e) + bitZ (k.val e)) :
    x = y ∧ f = k := by
  have hh : (bitZ ∘ flags x) + (bitZ ∘ f.val) = (bitZ ∘ flags y) + (bitZ ∘ k.val) := funext he
  have add (a b : E → ℤ) : scoreImage g (a+b) = scoreImage g a + scoreImage g b := by
    funext v
    simp [scoreImage,add_mul,sum_add_distrib]
  have hm := congrArg (scoreImage g) hh
  rw [add,add,(mem_filter.mp f.property).2,(mem_filter.mp k.property).2] at hm
  have hf := same_flags (x:=x) (y:=y) (by rw [ha]) (add_right_cancel hm)
  refine ⟨flag_ext ha hf,Subtype.ext ?_⟩
  funext e
  have hb := he e
  rw [hf] at hb
  have hi : Function.Injective bitZ := by
    intro a b h
    cases a <;> cases b <;> simp [bitZ] at h ⊢
  exact hi (add_left_cancel hb)

omit [Fintype V] [DecidableEq E] in
private theorem twin_ext {x y : Twin g h {i} {j}}
    (hl : leftBook g h i j x = leftBook g h i j y)
    (hr : rightBook g h i j x = rightBook g h i j y) : x=y := by
  rcases x with ⟨a, b,c⟩
  rcases y with ⟨a', b',c'⟩
  have he : a=a' := congrArg Sigma.fst hl
  subst a'
  simp [leftBook] at hl
  simp [rightBook] at hr
  rw [hl,hr]

theorem dual_injective {T : DualTable A C Y} {read : Y → Seen A C} (hne : i ≠ j)
    (ht : Recovers T i j read) : Function.Injective (dualOut g h z s i j T) := by
  intro x y hc
  have hh (e) := congrArg read (congrFun hc e)
  simp_rw [together g h z s i j hne ht] at hh
  have ha : x.1.1 = y.1.1 := funext fun e => congrArg Prod.fst (hh e)
  obtain ⟨hl,hf⟩ := recover_pair g z i (x:=leftBook g h i j x.1) (y:=leftBook g h i j y.1)
    (f:=x.2.1) (k:=y.2.1) ha (fun e => congrArg (fun a => a.2.1) (hh e))
  obtain ⟨hr,hk⟩ := recover_pair h s j (x:=rightBook g h i j x.1) (y:=rightBook g h i j y.1)
    (f:=x.2.2.1) (k:=y.2.2.1) ha (fun e => congrArg (fun a => a.2.2.1) (hh e))
  exact Prod.ext (twin_ext g h i j hl hr) (Prod.ext hf (Prod.ext hk
    (funext fun e => congrArg (fun a => a.2.2.2) (hh e))))

end AdderBounds.Graph.Config
