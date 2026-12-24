module
public import Patience.OrdersRecipeRawGeometryOperandsMachine

/-! # Actual raw prepared tape, operands, and template handoff
A finite move transfers selected order, original dimension/coordinate/quantum
banks and the prepared stream out of their actual original owners. It consumes
exactly one explicit high-width padding symbol from the template. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedGeometryHandoff

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Raw := RectanglePreparedTensorMachine.Config
abbrev Geo := RecipeRawGeometryOperandsMachine.Config
abbrev Tape := List TensorStreamMachine.Symbol

structure Prior where
  prepared : RectanglePreparedTensorMachine.Saved
  generator : TensorStreamGenerator.Config

inductive Config
  | waiting (c : Raw)
  | loaded (p : Prior) (t : Tape) (template : Word) (c : Geo)

def clear (s : RectanglePreparedTensorMachine.Saved) : RectanglePreparedTensorMachine.Saved :=
  let a := s.p
  let b := a.raw
  let c := b.raw
  let d := c.raw
  let e := d.raw
  let f := e.raw
  let g : RectangleRecipeInputMachine.Parked :=
    {f with dims := {f.dims with rows := [],columns := []},i := [],j := [],q := []}
  let e' := {e with raw := g}
  let d' := {d with raw := e'}
  let c' := {c with raw := d'}
  let b' := {b with raw := c'}
  let a' := {a with order := [], raw := b'}
  {s with template := [], p := a'}


def step : Config → Config
  | .waiting (.prepare s c) =>
    if c.phase=.done then
      match s.template with
      | false::z =>
        let p := s.p.raw.raw.raw.raw.raw
        .loaded ⟨clear s,{c with out := []}⟩ c.out z
          (RecipeRawGeometryOperandsMachine.start p.dims.rows p.dims.columns s.p.order p.q p.i p.j)
      | _ => .waiting (.prepare s c)
    else .waiting (.prepare s c)
  | q => q

theorem physical_launch {u w m n rank r q i j : ℕ} (t : Tape)
    (s : RectanglePreparedTensorMachine.Saved) (c : TensorStreamGenerator.Config)
    (hc : c.phase=.done) (hp : s.template=List.replicate (w+1) false)
    (hT : c.out=t) (hr : s.p.order=bits w r)
    (hframe :
      let p := s.p.raw.raw.raw.raw.raw
      p.dims=RectangleRawSimpleMachine.dim u m n rank ∧ p.i=bits u i ∧ p.j=bits u j ∧ p.q=bits u q) :
    step (.waiting (.prepare s c))=
      .loaded ⟨clear s,{c with out := []}⟩ t (List.replicate w false)
        (RecipeRawGeometryOperandsMachine.start (bits u m) (bits u n) (bits w r)
          (bits u q) (bits u i) (bits u j)) := by
  obtain ⟨hD,hI,hJ,hQ⟩ := hframe
  simp only [step,hc,ite_true,hp,List.replicate_succ,hT,hD,hr,hQ,hI,hJ]
  rfl

theorem cleared_owner (s : RectanglePreparedTensorMachine.Saved) :
    let p := (clear s).p.raw.raw.raw.raw.raw
    p.dims.rows=[] ∧ p.dims.columns=[] ∧ p.i=[] ∧ p.j=[] ∧ p.q=[] ∧
      (clear s).p.order=[] ∧ (clear s).template=[] ∧
      p.dims.rank=s.p.raw.raw.raw.raw.raw.dims.rank := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Patience.Orders.Query.RectanglePreparedGeometryHandoff
