module
public import Patience.OrdersStackLinker

/-! Relocate an actual child execution up to a specified active endpoint. The parent may dispatch an endpoint whose standalone child leads to a dead state, not just an immediate halt. The code agreement is checked only on actual steps of the certified prefix. -/
@[expose] public section
namespace Patience.Orders.Binary.StackTailLinker
open Turing StackLinker ConditionalTM2

variable {K J Λ Δ σ : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

theorem relocate_tail (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (stop : Λ → Prop)
    (hCode : ∀ q v s u {l : ℕ} {z : TM2.Cfg Γ Λ σ},
      TM2.step child ⟨some q,v,s⟩=some u →
      Ticks (TM2.step child) l u z → (∃ p,z.l=some p ∧ stop p) →
      parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ}
    (h : Ticks (TM2.step child) n a z) (hz : ∃ p,z.l=some p ∧ stop p)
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
      rcases b with ⟨p',v',s⟩
      obtain ⟨hq,hv,hs⟩ := hb
      change p'=some (tag q) at hq
      change v'=v at hv
      change project e s=r at hs
      subst p'
      subst v'
      subst r
      have hqCode := hCode q v (project e s) u h hu hz
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step parent ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,hqCode]
      have hRel := relocate_step e tag finish (child q) s v
      rw [hx] at hRel
      have hF (j : J) (hj : ∀ k, j≠e.slot k) : mid.stk j=s j :=
        relocate_frame e tag finish (child q) s v j hj
      obtain ⟨d,hD,hr,hF'⟩ := ih hz hRel
      exact ⟨d,.cons hM hD,hr,fun j hj => (hF' j hj).trans (hF j hj)⟩

end Patience.Orders.Binary.StackTailLinker
