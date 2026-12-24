module
public import Patience.OrdersStackLinker

/-! Relocate the prefix of a standard TM2 execution up to an active
endpoint which a parent can dispatch. The parent may specialize the
endpoint label instead of executing the standalone child's halt. -/
@[expose] public section
namespace Patience.Orders.Binary.StackActiveLinker
open Turing StackLinker ConditionalTM2

variable {K J Λ Δ σ : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

private theorem active_start (child : Λ → TM2.Stmt Γ Λ σ)
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ} (h : Ticks (TM2.step child) n a z)
    (hz : z.l≠none) : a.l≠none := by
  cases h with
  | nil _ => exact hz
  | cons h _ =>
    intro hn
    rcases a with ⟨p,v,s⟩
    cases p <;> simp [TM2.step] at h hn

/-- An active child prefix is relocated using only its actually
executed labels. No condition is imposed on how the parent treats the
terminal label at which the child would halt. -/
theorem relocate_active (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (hCode : ∀ q v s u, TM2.step child ⟨some q,v,s⟩=some u → u.l≠none →
      parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none)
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
      have huA := active_start child hu hz
      have hqCode := hCode q v (project e s) u h huA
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

end Patience.Orders.Binary.StackActiveLinker
