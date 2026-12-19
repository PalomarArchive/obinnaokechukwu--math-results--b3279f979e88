module

public import AdderBounds.TieBreak
public import AdderBounds.Regular

@[expose] public section

/-! # Lexicographically ordered edges and injectivity of the canonical words
The same enumeration determines the representative and the positions of the six-bit blocks.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {m : ℕ}
def Sorted (ρ : Fin m ≃ Label V) :=
  StrictMono (fun j => toLex (ρ j).val)
theorem sorted_exists (h : Fintype.card (Label V) = m) : ∃ ρ : Fin m ≃ Label V, Sorted ρ := by
  let L := {p : Lex (V × V) // (ofLex p).1 < (ofLex p).2}
  let e : L ≃ Label V := Equiv.subtypeEquiv ofLex (fun _ => Iff.rfl)
  let r := Fintype.orderIsoFinOfCardEq L ((Fintype.card_congr e).trans h)
  refine ⟨r.toEquiv.trans e,?_⟩
  intro i j hij
  exact r.strictMono hij

def order (h : Fintype.card (Label V) = m) : Fin m ≃ Label V :=
  (sorted_exists h).choose

variable (ρ : Fin m ≃ E) (d : E → Edge V)
def flag (x : FlagBook d two.active) (e : E) :=
  decide (e ∈ firstRep ρ d (mask two.active x.1) x.2.val)
def pack (w : E → Six) : Word (m*6) (Fin 2) := fun j =>
  let p := finProdFinEquiv.symm j
  w (ρ p.1) p.2
def first (x : FlagBook d two.active) :=
  pack ρ (fun e => bits6 (a2 (x.1 e) (flag ρ d x e)))
def second (y : ↥(score2 d (target d))) :=
  pack ρ (fun e => bits6 (b2 (y.val e)))

private theorem active (x : FlagBook d two.active) (e : E) (he : flag ρ d x e = true) :
    x.1 e ∈ two.active := by
  have h := (mem_filter.mp (firstRep_spec ρ d _ _ x.2.property).1).1
  exact (mem_filter.mp (mem_powerset.mp h (of_decide_eq_true he))).2

private theorem image (x : FlagBook d two.active) :
    scoreImage d (bitZ ∘ flag ρ d x) = x.2.val := by
  funext v
  have h := congrFun (mem_filter.mp (firstRep_spec ρ d _ _ x.2.property).1).2 v
  rw [Finset.sum_apply] at h
  unfold scoreImage flag bitZ
  simpa [ite_mul] using h

omit [Fintype E] [DecidableEq E] in
private theorem recover (w : E → Six) (e : E) (i : Fin 6) :
    pack ρ w (finProdFinEquiv (ρ.symm e,i)) = w e i := by
  simp [pack]

omit [Fintype V] [DecidableEq E] in
private theorem split (x y : E → ℤ) :
    scoreImage d (x+y) = scoreImage d x + scoreImage d y := by
  funext v
  simp [scoreImage,add_mul,sum_add_distrib]

private abbrev Input (d : E → Edge V) := FlagBook d two.active × ↥(score2 d (target d))
private def localAt (x : Input d) (e : E) : LocalTuple (Fin 15) (Fin 16) Unit :=
  (x.1.1 e,flag ρ d x.1 e,x.2.val e,())

set_option maxHeartbeats 500000 in
theorem ordered_inj : Function.Injective (plus2 (first ρ d) (second ρ d)) := by
  intro x y h
  have hu (e : E) : two.out (localAt ρ d x e) = two.out (localAt ρ d y e) := by
    funext i
    have he := congrFun h (finProdFinEquiv (ρ.symm e,i))
    simp only [plus2,first,second,recover] at he
    exact he
  have hxy (e : E) := two_valid (localAt ρ d x e) (localAt ρ d y e) (active ρ d x.1 e) (active ρ d y.1 e) (hu e)
  have ha : mask two.active x.1.1 = mask two.active y.1.1 := by
    ext e
    have he := congrArg Prod.fst (hxy e).1
    simp only [mask,mem_filter,mem_univ,true_and]
    exact decide_eq_true_iff.symm.trans ((iff_of_eq (congrArg (fun b => b = true) he)).trans
      decide_eq_true_iff)
  have hm : observed (state2 ∘ x.2.val) = observed (state2 ∘ y.2.val) := by
    ext e
    have he : (state2 (x.2.val e)).isSome = (state2 (y.2.val e)).isSome :=
      congrArg (fun a => a.2.1) (hxy e).1
    simp [observed,he]
  have hs : scoreImage d (two.score ∘ x.2.val) = scoreImage d (two.score ∘ y.2.val) :=
    (mem_filter.mp x.2.property).2.trans ((congrArg (target d) hm).trans
      (mem_filter.mp y.2.property).2.symm)
  have he : bitZ ∘ flag ρ d x.1 + two.score ∘ x.2.val =
      bitZ ∘ flag ρ d y.1 + two.score ∘ y.2.val :=
    funext fun e => congrArg (fun a => a.2.2) (hxy e).1
  have hi := congrArg (scoreImage d) he
  rw [split,split,hs,image,image] at hi
  have hw := add_right_cancel hi
  have hf : flag ρ d x.1 = flag ρ d y.1 := by
    funext e
    unfold flag
    rw [hw,ha]
  have hall (e : E) := (hxy e).2 (congrFun hf e)
  have h₁ : x.1.1=y.1.1 := funext fun e => congrArg Prod.fst (hall e)
  have h₂ : x.2.val=y.2.val := funext fun e => congrArg (fun a => a.2.2.1) (hall e)
  exact Prod.ext (Sigma.ext h₁ (Subtype.heq_iff_coe_eq (by intro a; rw [h₁]) |>.mpr hw)) (Subtype.ext h₂)

end AdderBounds.Graph.Clique
