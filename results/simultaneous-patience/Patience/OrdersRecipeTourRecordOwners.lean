module
public import Patience.OrdersRecipeTourTraceTM2

/-! # Literal finite record-owner handoff.
No word is copied or rebuilt here: the finite tags name the already occupied
physical banks. At most three records, and all six possible payload owners
are pairwise distinct. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourTraceTM2
open Patience.Orders.Binary
open StackLinker

def firstOwners (t : Tail) (a : Bool) : Bank × Bank :=
  (firstSlot t .row,firstSlot t (RecipeTourFirstReadTM2.colBank a))
def repeatOwners (b : Bool) : Bank × Bank :=
  (repeatSlot .row,repeatSlot (RecipeTourFirstReadTM2.colBank b))
def mainOwners (r : RecipeTourMainReadTM2.Result) : List (Bank × Bank) :=
  match r with
  | .empty => []
  | .pair c a b =>
    [(mainSlot (.prep .rowU),mainSlot (RecipeTourMainReadTM2.leftSlot c (RecipeTourColumnTM2.outputBank a))),
     (mainSlot (.prep .rowV),mainSlot (RecipeTourMainReadTM2.rightSlot (RecipeTourColumnTM2.outputBank b)))]
def recordOwners : Result → List (Bank × Bank)
  | .empty => []
  | .single a => [firstOwners .single a]
  | .repeatFirst a b => [firstOwners .repeatFirst a,repeatOwners b]
  | .main a b => firstOwners .main a::mainOwners b

def recordView (s : Stacks) (p : Bank × Bank) : RecipeTourFirstReadMachine.Read :=
  ⟨s p.1,s p.2⟩

theorem recordOwners_view (r : Result) (s : Stacks) :
    (recordOwners r).map (recordView s)=output r s := by
  cases r with
  | empty | single _ | repeatFirst _ _ => rfl
  | main a b =>
    cases b <;> simp [recordOwners,mainOwners,recordView,output,firstRecord,firstOwners,
      RecipeTourMainReadTM2.output,project,mainLayout]

theorem recordOwners_length (r : Result) : (recordOwners r).length≤3 := by
  cases r with
  | main a b => cases b <;> decide +revert
  | _ => decide +revert

theorem recordOwners_distinct (r : Result) :
    ((recordOwners r).flatMap (fun p => [p.1,p.2])).Nodup := by
  cases r with
  | empty => decide
  | single a => cases a <;> decide
  | repeatFirst a b => cases a <;> cases b <;> decide
  | main a b =>
    cases a <;> cases b
    all_goals first | decide | (rename_i c a b; cases a <;> cases b <;> cases c <;> first | decide | (rename_i x y; cases x <;> cases y <;> decide))

/-- Natural slot indices are bounded by three, never a run-time address or
input-sized index. -/
def recordOwnerAt (r : Result) (k : Fin 3) : Option (Bank × Bank) :=
  (recordOwners r)[k.val]?

theorem recordOwnerAt_view (r : Result) (s : Stacks) (k : Fin 3) :
    (recordOwnerAt r k).map (recordView s)=(output r s)[k.val]? := by
  rw [←recordOwners_view,List.getElem?_map]
  rfl

end Patience.Orders.Query.RecipeTourTraceTM2
