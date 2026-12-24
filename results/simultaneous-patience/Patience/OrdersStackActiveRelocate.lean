module
public import Patience.OrdersStackActiveRetag

/-! # Injective physical-bank relocation of an active trace

Relocate improving scope precisely: the child execution never reaches
a halted configuration before the source terminal active state.
The enclosing machine may replace that state's outgoing step.
Every unmapped parent bank is preserved. -/
@[expose] public section
namespace Patience.Orders.Binary.StackActiveRelocate
open Turing StackLinker
open ConditionalTM2 (Ticks)

variable {K J Λ Δ σ : Type} {Γ : K → Type} {Ω : J → Type} [DecidableEq K] [DecidableEq J]

theorem run (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (code : ∀ (q : Λ) (v : σ) (s : ∀ j,List (Ω j)),
      (TM2.stepAux (child q) v (project e s)).l.isSome →
        parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a z : TM2.Cfg Γ Λ σ}
    (h : Ticks (TM2.step child) n a z) (hz : z.l.isSome)
    {b : TM2.Cfg Ω Δ σ} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step parent) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k, j≠e.slot k) → d.stk j=b.stk j) := by
  induction h generalizing b with
  | nil _ => exact ⟨b,.nil b,hb,fun _ _ => rfl⟩
  | @cons n a u z h hu ih =>
    have active := StackActiveRetag.active_of_active hu hz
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
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      rw [←hx] at active
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step parent ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,code q v s active]
      have move := relocate_step e tag finish (child q) s v
      rw [hx] at move
      obtain ⟨d,hD,hr,hf⟩ := ih hz (b := mid) ⟨move.1,move.2.1,move.2.2⟩
      have frame (j : J) (hj : ∀ k, j≠e.slot k) : mid.stk j=s j :=
        relocate_frame e tag finish (child q) s v j hj
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf j hj).trans (frame j hj)⟩

theorem active_to_next (e : Layout Γ Ω) (tag : Λ → Δ) (finish : σ → Δ)
    (child : Λ → TM2.Stmt Γ Λ σ) (parent : Δ → TM2.Stmt Ω Δ σ)
    (code : ∀ (q : Λ) (v : σ) (s : ∀ j,List (Ω j)),
      (TM2.stepAux (child q) v (project e s)).l.isSome →
        parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a : TM2.Cfg Γ Λ σ} {p : Λ} {r : σ} {f : ∀ k,List (Γ k)}
    (h : Ticks (TM2.step child) n a ⟨some p,r,f⟩)
    {b : TM2.Cfg Ω Δ σ} (hb : Related e tag finish a b) :
    ∃ t : ∀ j,List (Ω j), Ticks (TM2.step parent) n b ⟨some (tag p),r,t⟩ ∧
      project e t=f ∧ (∀ j, (∀ k, j≠e.slot k) → t j=b.stk j) := by
  obtain ⟨⟨q,v,t⟩,ht,he,hf⟩ := run e tag finish child parent code h rfl hb
  obtain ⟨hq,hv,hs⟩ := he
  change q=some (tag p) at hq
  change v=r at hv
  change project e t=f at hs
  subst q
  subst v
  exact ⟨t,ht,hs,hf⟩

omit [DecidableEq K] [DecidableEq J] in
theorem frame_eq (e : Layout Γ Ω) (s t : ∀ j,List (Ω j))
    (inside : project e s=project e t)
    (outside : ∀ j, (∀ k, j≠e.slot k) → s j=t j) :
    s=t := by
  classical
  funext j
  by_cases h : ∃ k, e.slot k=j
  · obtain ⟨k,rfl⟩ := h
    have q := congrArg (List.map (e.symbols k)) (congrFun inside k)
    simp only [project,List.map_map,Function.comp_def,Equiv.apply_symm_apply] at q
    change List.map id (s (e.slot k))=List.map id (t (e.slot k)) at q
    rwa [List.map_id,List.map_id] at q
  · exact outside j (fun k eq => h ⟨k,eq.symm⟩)

end Patience.Orders.Binary.StackActiveRelocate
