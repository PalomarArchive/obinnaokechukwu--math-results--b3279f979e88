module
public import Patience.OrdersPreparedTapeCopiesMachine

/-! # Finite handoff from actual Tour trace to independently owned record banks
The source transcript has at most three records. Each transfer below moves
named stack banks to fixed output slots and blanks the exact previous owner.
The physical machine does not first construct a variable-length list. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourRecordsMachine

abbrev F := RecipeTourFirstReadMachine.Config
abbrev M := RecipeTourMainReadMachine.Config
abbrev T := RecipeTourTraceMachine.Config
abbrev Read := RecipeTourFirstReadMachine.Read

def Read.empty : Read := ⟨[],[]⟩

inductive Block
  | nil
  | once (a : Read)
  | twice (a b : Read)
  | thrice (a b c : Read)
deriving DecidableEq, Repr

def view : Block → List Read
  | .nil => []
  | .once a => [a]
  | .twice a b => [a,b]
  | .thrice a b c => [a,b,c]

def takeFirst : F → Option (Read × F)
  | .column row f c =>
    (RecipeTourMainReadMachine.takeColumn c).map (fun (a,z) => (⟨row,a⟩,.column [] f z))
  | _ => none

inductive MainBlock
  | none | pair (a b : Read)
deriving DecidableEq, Repr

def MainBlock.view : MainBlock → List Read
  | .none => []
  | .pair a b => [a,b]

def takeMain : M → Option (MainBlock × M)
  | .equal b e => some (.none,.equal b e)
  | .absent k s => some (.none,.absent k s)
  | .right a v t s c₀ c =>
    (RecipeTourMainReadMachine.takeColumn c).map (fun (b,z) =>
      (.pair a ⟨v,b⟩,.right Read.empty [] t s c₀ z))
  | _ => none

def take : T → Option (Block × T)
  | .empty r x y => some (.nil,.empty r x y)
  | .single r y f => (takeFirst f).map (fun (a,f') => (.once a,.single r y f'))
  | .repeated r f m => do
    let (a,f') ← takeFirst f
    let (b,m') ← takeFirst m
    pure (.twice a b,.repeated r f' m')
  | .full f m => do
    let (a,f') ← takeFirst f
    let (other,m') ← takeMain m
    pure (match other with | .none => .once a | .pair b c => .thrice a b c,.full f' m')
  | _ => none

inductive Config
  | before (t : T)
  | after (b : Block) (t : T)
deriving DecidableEq, Repr

def step : Config → Config
  | .before t =>
    match take t with
    | none => .before t
    | some (b,z) => .after b z
  | c => c

theorem takeFirst_result (f : F) :
    (takeFirst f).map Prod.fst=RecipeTourFirstReadMachine.result f := by
  cases f <;> try rfl
  rename_i row parked c
  cases c <;> rfl

theorem takeMain_result (m : M) :
    (takeMain m).map (fun p => p.1.view)=RecipeTourMainReadMachine.result m := by
  cases m <;> try rfl
  rename_i a v t s c₀ c
  cases c <;> rfl

theorem take_result (t : T) : (take t).map (fun p => view p.1)=RecipeTourTraceMachine.result t := by
  cases t <;> try rfl
  · rename_i r y f
    have e := takeFirst_result f
    cases ht : takeFirst f with
    | none => simpa [ht,take,RecipeTourTraceMachine.result] using congrArg (fun q => q.map (fun a => [a])) e
    | some p =>
      obtain ⟨a,f'⟩ := p
      simp [ht] at e
      simp [take,ht,view,RecipeTourTraceMachine.result,←e]
  · rename_i r f m
    have a := takeFirst_result f
    have b := takeFirst_result m
    cases hf : takeFirst f with
    | none => simp [hf] at a; simp [take,hf,RecipeTourTraceMachine.result,←a]
    | some p =>
      obtain ⟨x,f'⟩ := p
      simp [hf] at a
      cases hm : takeFirst m with
      | none => simp [hm] at b; simp [take,hf,hm,RecipeTourTraceMachine.result,←a,←b]
      | some q =>
        obtain ⟨y,m'⟩ := q
        simp [hm] at b
        simp [take,hf,hm,view,RecipeTourTraceMachine.result,←a,←b]
  · rename_i f m
    have a := takeFirst_result f
    have b := takeMain_result m
    cases hf : takeFirst f with
    | none => simp [hf] at a; simp [take,hf,RecipeTourTraceMachine.result,←a]
    | some p =>
      obtain ⟨x,f'⟩ := p
      simp [hf] at a
      cases hm : takeMain m with
      | none => simp [hm] at b; simp [take,hf,hm,RecipeTourTraceMachine.result,←a,←b]
      | some q =>
        obtain ⟨y,m'⟩ := q
        simp [hm] at b
        cases y <;> simp [take,hf,hm,MainBlock.view,view,RecipeTourTraceMachine.result,←a,←b]

theorem physical_handoff (t : T) (xs : List Read) (h : RecipeTourTraceMachine.result t=some xs) :
    ∃ b z, step (.before t)=.after b z ∧ view b=xs := by
  have e := take_result t
  rw [h] at e
  cases ht : take t with
  | none => simp [ht] at e
  | some p =>
    obtain ⟨b,z⟩ := p
    simp only [ht,Option.map_some,Option.some.injEq] at e
    exact ⟨b,z,by simp [step,ht],e⟩

end Patience.Orders.Query.RecipeTourRecordsMachine
