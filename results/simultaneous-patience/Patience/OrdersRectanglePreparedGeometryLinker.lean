module
public import Patience.OrdersRectanglePreparedGeometryTM2

/-! # Physical active-prefix linking to a polystage terminal

The completed geometry's outgoing step goes to an invalid sink, not
immediately to a halted phase. Its verified active prefix can still
be relabelled into the caller: induct over real transitions and retain
the source suffix proving that no executed transition is from a
completed geometry label. This is not an assumption about cost. -/
@[expose] public section
namespace Patience.Orders.Binary.StackActiveSinkLink
open Turing StackLinker
open ConditionalTM2 (Ticks)

variable {K J Λ Δ σ : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

theorem run (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (ready : Λ → Prop)
    (code : ∀ q, ¬ ready q → parent (tag q)=relocate e tag finish (child q))
    (sink : ∀ q v s n z, ready q → (∃ l, z.l=some l ∧ ready l) →
      ¬ Ticks (TM2.step child) (n+1) ⟨some q,v,s⟩ z)
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ}
    (h : Ticks (TM2.step child) n a z) (hz : ∃ l, z.l=some l ∧ ready l)
    {b : TM2.Cfg Ω Δ σ} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step parent) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k, j≠e.slot k) → d.stk j=b.stk j) := by
  induction h generalizing b with
  | nil _ => exact ⟨b,.nil b,hb,fun _ _ => rfl⟩
  | @cons n a u z h hu ih =>
    rcases a with ⟨p,v,r⟩
    cases p with
    | none => cases h
    | some q =>
      have hn : ¬ready q := fun hq => sink q v r n z hq hz (.cons h hu)
      rcases b with ⟨p',v',s⟩
      obtain ⟨hq,hv,hs⟩ := hb
      change p'=some (tag q) at hq
      change v'=v at hv
      change project e s=r at hs
      subst p'
      subst v'
      subst r
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step parent ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,code q hn]
      have move := relocate_step e tag finish (child q) s v
      rw [hx] at move
      obtain ⟨d,hD,hr,hf⟩ := ih hz (b := mid) ⟨move.1,move.2.1,move.2.2⟩
      have frame (j : J) (hj : ∀ k, j≠e.slot k) : mid.stk j=s j :=
        relocate_frame e tag finish (child q) s v j hj
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf j hj).trans (frame j hj)⟩

end Patience.Orders.Binary.StackActiveSinkLink

namespace Patience.Orders.Query.RectanglePreparedGeometryTM2
open Turing Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks)

def ready : Phase → Prop
  | .geo (.number _ (.done _ _)) => True
  | _ => False

theorem ready_sink (A : ℕ) (q : Phase) (v : Register) (s : Stacks) (n : ℕ) (z : Cfg)
    (hq : ready q) (hz : ∃ l, z.l=some l ∧ ready l) :
    ¬Ticks (TM2.step (machine A)) (n+1) ⟨some q,v,s⟩ z := by
  have hp : ∃ b row col, q=.geo (.number b (.done row col)) := by
    cases q with
    | geo q =>
      cases q with
      | number b p => cases p <;> (first | exact ⟨_,_,_,rfl⟩ | cases hq)
      | _ => cases hq
    | _ => cases hq
  obtain ⟨b,row,col,rfl⟩ := hp
  intro h
  cases h with
  | cons h h' =>
    change some (⟨some (.geo .invalid),v,s⟩ : Cfg)=some _ at h
    cases h
    cases h' with
    | nil => obtain ⟨_,e,H⟩ := hz; cases e; cases H
    | cons h h' =>
      change some (⟨some .invalid,v,s⟩ : Cfg)=some _ at h
      cases h
      cases h' with
      | nil => obtain ⟨_,e,H⟩ := hz; cases e; cases H
      | cons h h' =>
        change some (⟨none,v,s⟩ : Cfg)=some _ at h
        cases h
        cases h' with
        | nil => obtain ⟨_,e,_⟩ := hz; cases e
        | cons h _ => cases h

theorem link_ready {J Δ : Type} {Ω : J → Type} [DecidableEq J]
    (A : ℕ) (e : Layout Alphabet Ω) (tag : Phase → Δ) (finish : Register → Δ)
    (parent : Δ → TM2.Stmt Ω Δ Register)
    (code : ∀ q, ¬ready q → parent (tag q)=relocate e tag finish (machine A q))
    {n : ℕ} {a : Cfg} {b : Bool} {row col : RecipeLabelTM2.Kind}
    {v : Register} {s : Stacks}
    (h : Ticks (TM2.step (machine A)) n a ⟨some (.geo (.number b (.done row col))),v,s⟩)
    {x : TM2.Cfg Ω Δ Register} (hx : Related e tag finish a x) :
    ∃ t, Ticks (TM2.step parent) n x ⟨some (tag (.geo (.number b (.done row col)))),v,t⟩ ∧
      project e t=s ∧ (∀ j, (∀ k, j≠e.slot k) → t j=x.stk j) := by
  obtain ⟨⟨q,r,t⟩,R,⟨Q,V,S⟩,F⟩ := StackActiveSinkLink.run e tag finish (machine A) parent ready code
    (ready_sink A) h ⟨_,rfl,trivial⟩ hx
  change q=some (tag (.geo (.number b (.done row col)))) at Q
  change r=v at V
  change project e t=s at S
  subst q
  subst r
  exact ⟨t,R,S,F⟩

end Patience.Orders.Query.RectanglePreparedGeometryTM2
