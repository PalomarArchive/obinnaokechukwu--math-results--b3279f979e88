module
public import Patience.OrdersPaleyDecoderDrainAlias

/-! # Physical cleanup of the actual outer Paley wrapper banks
The two address decoders use the 13-bank embedded schedule and alias
the real left/right records. The four actual fanout banks own the
degree inputs and work. No aliased decoder count or inner field view
is traversed twice. FullField's other scratch is retained.
-/
@[expose] public section
namespace Patience.Orders.Query.PaleyOuterDrainMachine

abbrev Body := DecodedPaleyQueryMachine.Config

inductive DegreeBank where
  | source | scratch | copyA | copyB
deriving DecidableEq, Repr

private def degreeCode : DegreeBank → Fin 4
  | .source => 0 | .scratch => 1 | .copyA => 2 | .copyB => 3

instance : Finite DegreeBank := Finite.of_injective degreeCode
  (by intro x y h; cases x <;> cases y <;> simp_all [degreeCode])

inductive Phase where
  | decoder (left : Bool) (bank : Option PaleyDecoderDrainMachine.Bank)
  | degree (bank : DegreeBank) | result | done
deriving DecidableEq, Repr

private def phaseCode : Phase → (Bool × Option PaleyDecoderDrainMachine.Bank) ⊕
    (DegreeBank ⊕ Bool)
  | .decoder l b => .inl (l,b)
  | .degree b => .inr (.inl b)
  | .result => .inr (.inr false)
  | .done => .inr (.inr true)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : Body
deriving DecidableEq, Repr

abbrev Control := Phase × DecodedPaleyQueryMachine.Control

def control (c : Config) : Control := ⟨c.phase,DecodedPaleyQueryMachine.control c.body⟩

def decoder (l : Bool) (c : Body) : PaleyAddressDecodeMachine.Config :=
  if l then c.left else c.right

def writeDecoder (l : Bool) (c : Body) (z : PaleyAddressDecodeMachine.Config) : Body :=
  if l then {c with left := z} else {c with right := z}

def placeDecoder (l : Bool) (c : Body) (z : PaleyDecoderDrainMachine.Config) : Config :=
  ⟨.decoder l z.current,writeDecoder l c z.body⟩

def getDegree (b : DegreeBank) (c : Body) : List Unit :=
  match b with
  | .source => c.degree.source | .scratch => c.degree.scratch
  | .copyA => c.degree.copyA | .copyB => c.degree.copyB

def writeDegree (b : DegreeBank) (c : Body) (xs : List Unit) : Body :=
  {c with degree := match b with
    | .source => {c.degree with source := xs} | .scratch => {c.degree with scratch := xs}
    | .copyA => {c.degree with copyA := xs} | .copyB => {c.degree with copyB := xs}}

def degreeNext : DegreeBank → Phase
  | .source => .degree .scratch
  | .scratch => .degree .copyA
  | .copyA => .degree .copyB
  | .copyB => .result

def step (c : Config) : Config :=
  match c.phase with
  | .decoder true none => {c with phase := .decoder false (some .input)}
  | .decoder false none => {c with phase := .degree .source}
  | .decoder l (some b) =>
    placeDecoder l c.body (PaleyDecoderDrainMachine.nestedStep ⟨some b,decoder l c.body⟩)
  | .degree b =>
    match getDegree b c.body with
    | [] => {c with phase := degreeNext b}
    | _::xs => {c with body := writeDegree b c.body xs}
  | .result =>
    match c.body.out with
    | [] => {c with phase := .done}
    | _::xs => {c with body := {c.body with out := xs}}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : Body) : Config := ⟨.decoder true (some .input),c⟩

def price (c : Body) : ℕ :=
  PaleyDecoderDrainMachine.costFor PaleyDecoderDrainMachine.nestedInventory c.left+
  PaleyDecoderDrainMachine.costFor PaleyDecoderDrainMachine.nestedInventory c.right+
  c.degree.source.length+c.degree.scratch.length+c.degree.copyA.length+c.degree.copyB.length+
  c.out.length+7

end Patience.Orders.Query.PaleyOuterDrainMachine
