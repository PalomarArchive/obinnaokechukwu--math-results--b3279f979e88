module
public import Patience.OrdersStackLinker

/-! Exact one-transition lifting for a child on a typed view of parent
physical stacks. Projection and frame are enough to identify the entire
actual successor, not merely its output. -/
@[expose] public section
namespace Patience.Orders.Binary.StackExactStep
open Turing Function StackLinker
variable {K J L D V : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

/-- Exact parent step with active child successor and unchanged frame. -/
theorem embed_step (e : Layout Γ Ω) (tag : L → D) (finish : V → D)
    (child : L → TM2.Stmt Γ L V) (parent : D → TM2.Stmt Ω D V)
    (q q' : L) (v v' : V) (s t : ∀ j,List (Ω j))
    (hCode : parent (tag q)=relocate e tag finish (child q))
    (hChild : TM2.step child ⟨some q,v,project e s⟩=some ⟨some q',v',project e t⟩)
    (hFrame : ∀ j, (∀ k,j≠e.slot k) → t j=s j) :
    TM2.step parent ⟨some (tag q),v,s⟩=some ⟨some (tag q'),v',t⟩ := by
  have hx : TM2.stepAux (child q) v (project e s)=⟨some q',v',project e t⟩ :=
    Option.some.inj hChild
  let mid := TM2.stepAux (relocate e tag finish (child q)) v s
  have hM : TM2.step parent ⟨some (tag q),v,s⟩=some mid := by rw [TM2.step,hCode]
  have hRel := relocate_step e tag finish (child q) s v
  rw [hx] at hRel
  change Related e tag finish ⟨some q',v',project e t⟩ mid at hRel
  have hS : mid.stk=t := by
    funext j
    by_cases hm : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hRel.2.2 k)
    · have hn : ∀ k,j≠e.slot k := fun k h=>hm ⟨k,h⟩
      exact (relocate_frame e tag finish (child q) s v j hn).trans (hFrame _ hn).symm
  have hEq : mid=⟨some (tag q'),v',t⟩ := by
    rcases mid with ⟨p,w,r⟩
    obtain ⟨hp,hv,_⟩ := hRel
    change p=some (tag q') at hp
    change w=v' at hv
    change r=t at hS
    subst p; subst w; subst r; rfl
  rwa [hEq] at hM

end Patience.Orders.Binary.StackExactStep
