module
public import Patience.OrdersStackLinker

/-! # Exact auxiliary stack instruction transfer after a literal probe
A parent can use an actual finite peek before a child instruction. The
same projected child successor and disjoint frame identify its exact
parent stack successor even when the parent's register was set by that
probe. This is the auxiliary version of the standard relocation lemma.
-/
@[expose] public section
namespace Patience.Orders.Binary.SquareStackAux
open Turing Function StackLinker
variable {K J L D V : Type} {Γ : K → Type} {Ω : J → Type}
  [DecidableEq K] [DecidableEq J]

theorem embed_aux (e : Layout Γ Ω) (tag : L → D) (finish : V → D)
    (q : TM2.Stmt Γ L V) (q' : L) (v v' : V) (s t : ∀ j,List (Ω j))
    (hChild : TM2.stepAux q v (project e s)=⟨some q',v',project e t⟩)
    (hFrame : ∀ j, (∀ k,j≠e.slot k) → t j=s j) :
    TM2.stepAux (relocate e tag finish q) v s=⟨some (tag q'),v',t⟩ := by
  let mid := TM2.stepAux (relocate e tag finish q) v s
  have hr := relocate_step e tag finish q s v
  rw [hChild] at hr
  change Related e tag finish ⟨some q',v',project e t⟩ mid at hr
  have hs : mid.stk=t := by
    funext j
    by_cases hm : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hr.2.2 k)
    · have hn : ∀ k,j≠e.slot k := fun k h=>hm ⟨k,h⟩
      exact (relocate_frame e tag finish q s v j hn).trans (hFrame _ hn).symm
  change mid=⟨some (tag q'),v',t⟩
  rcases mid with ⟨p,w,r⟩
  obtain ⟨hp,hv,_⟩ := hr
  change p=some (tag q') at hp
  change w=v' at hv
  change r=t at hs
  subst p;subst w;subst r;rfl

end Patience.Orders.Binary.SquareStackAux
