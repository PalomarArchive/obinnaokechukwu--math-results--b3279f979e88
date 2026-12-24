module
public import Patience.OrdersRecipeSquareShapeTM2
public import Patience.OrdersRecipeGeometryShapeCopiesTM2
public import Patience.OrdersRecipeLabelTM2
public import Patience.OrdersRecipeNumberedGeometryMachine

/-! # Actual shape and both numbered label owners on a standard stack machine.
The shape output owners become the input owners of the four copying scans;
each label consumes its own physical copies. The finite row tag survives
the entire column run, and each result's data stays in its own banks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeNumberedGeometryTM2
open Turing Patience.Orders.Binary StackLinker Patience.TourBorder
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev K := RecipeLabelTM2.Kind
inductive Bank
  | shape (b : RecipeSquareShapeTM2.Bank)
  | copies (b : RecipeGeometryShapeCopiesTM2.Bank)
  | label (col : Bool) (b : RecipeLabelTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | shape (p : RecipeSquareShapeTM2.Phase)
  | copies (p : RecipeGeometryShapeCopiesTM2.Phase)
  | row (p : RecipeLabelTM2.Phase)
  | col (k : K) (p : RecipeLabelTM2.Phase)
  | done (row col : K)
  | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def shapeLayout : Layout RecipeSquareShapeTM2.Alphabet Alphabet :=
  ⟨⟨Bank.shape,fun _ _ h => Bank.shape.inj h⟩,fun _ => Equiv.refl Bool⟩

def copiesSlot : RecipeGeometryShapeCopiesTM2.Bank → Bank
  | .game => .shape .order | .rowSquare => .shape .square | .rowPad => .shape .padding
  | b => .copies b
def copiesLayout : Layout RecipeGeometryShapeCopiesTM2.Alphabet Alphabet :=
  ⟨⟨copiesSlot,by intro a b h; cases a <;> cases b <;> simp_all [copiesSlot]⟩,fun _ => Equiv.refl Bool⟩

def labelSlot : Bool → RecipeLabelTM2.Bank → Bank
  | false,.order => .copies .rowOrder
  | true,.order => .copies .colOrder
  | false,.square => .shape .square
  | true,.square => .copies .colSquare
  | false,.padding => .shape .padding
  | true,.padding => .copies .colPad
  | c,b => .label c b
def labelLayout (c : Bool) : Layout RecipeLabelTM2.Alphabet Alphabet :=
  ⟨⟨labelSlot c,by intro a b h; cases c <;> cases a <;> cases b <;> simp_all [labelSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .shape p => relocate shapeLayout Phase.shape (fun _ => .copies (RecipeGeometryShapeCopiesTM2.beginScan .first)) (RecipeSquareShapeTM2.machine p)
  | .copies p => relocate copiesLayout Phase.copies (fun _ => .row (RecipeLabelTM2.litStart .zero)) (RecipeGeometryShapeCopiesTM2.machine p)
  | .row (.done k) => .goto (fun _ => .col k (RecipeLabelTM2.litStart .zero))
  | .row p => relocate (labelLayout false) Phase.row (fun _ => .invalid) (RecipeLabelTM2.machine p)
  | .col k (.done j) => .goto (fun _ => .done k j)
  | .col k p => relocate (labelLayout true) (Phase.col k) (fun _ => .invalid) (RecipeLabelTM2.machine p)
  | .done _ _ | .invalid => .halt

def start (N r i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.shape (.wire .read)),v,fun
    | .shape b => RecipeSquareShapeTM2.owned N r [] [] [] [] [] [] [] [] [] [] b
    | .label false .index => i
    | .label true .index => j
    | _ => []⟩

def rowAction (k : K) (s : Stacks) : RecipeLabelMachine.Encoded :=
  RecipeLabelTM2.action k (fun b => s (labelSlot false b))
def colAction (k : K) (s : Stacks) : RecipeLabelMachine.Encoded :=
  RecipeLabelTM2.action k (fun b => s (labelSlot true b))

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | shape p => rw [machine,relocate_calls]; exact RecipeSquareShapeTM2.stack_calls p
  | copies p => rw [machine,relocate_calls]; exact RecipeGeometryShapeCopiesTM2.stack_calls p
  | row p => cases p <;> first | exact Nat.zero_le _ | (simp only [machine,relocate_calls]; exact RecipeLabelTM2.stack_calls _)
  | col k p => cases p <;> first | exact Nat.zero_le _ | (simp only [machine,relocate_calls]; exact RecipeLabelTM2.stack_calls _)
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem active_start {K L : Type} [DecidableEq K]
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    {n : ℕ} {a z : TM2.Cfg (fun _ : K => Bool) L Register}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none) : a.l≠none := by
  cases h with
  | nil => exact hz
  | cons h _ => intro e; rcases a with ⟨p,v,s⟩; change p=none at e; subst p; cases h

private theorem link_active {K L : Type} [DecidableEq K] (e : Layout (fun _ : K => Bool) Alphabet)
    (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    (hcode : ∀ p, child p≠.halt → machine (tag p)=relocate e tag finish (child p))
    {n : ℕ} {a z : TM2.Cfg (fun _ : K => Bool) L Register}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none)
    {b : Cfg} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step machine) n b d ∧ Related e tag finish z d ∧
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
      have hnot : child q≠.halt := by
        intro he
        have hu' : u.l=none := by
          have h' := Option.some.inj h
          change TM2.stepAux (child q) v (project e s)=u at h'
          rw [he] at h'
          rw [←h']; rfl
        exact active_start child hu hz hu'
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step machine ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,hcode q hnot]
      have hh := relocate_step e tag finish (child q) s v
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      rw [hx] at hh
      obtain ⟨d,hD,hr,hf'⟩ := ih hz hh
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf' j hj).trans (relocate_frame e tag finish (child q) s v j hj)⟩

theorem encoded_geometry {u N r : ℕ} (hr : 0<r) (hN : N<2^u) (hf : r*r+r+3≤N)
    (i j : Fin N) (v : Register) :
    let p := RecipeNumberedGeometryMachine.pads N r
    ∃ k≤RecipeNumberedGeometryMachine.price u+2, ∃ z a b s,
      Ticks (TM2.step machine) k (start (bits u N) (bits u r) (bits u i) (bits u j) v)
        ⟨some (.done a b),z,s⟩ ∧
      s (.shape .order)=bits u r ∧
      rowAction a s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) ∧
      colAction b s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) := by
  intro p
  let A := bits u N
  let R := bits u r
  let S := bits u (r*r)
  let P := bits u p
  let I := bits u i
  let J := bits u j
  have hR : r<2^u := by omega
  have hS : r*r<2^u := by omega
  have hP : p<2^u := by unfold p RecipeNumberedGeometryMachine.pads; omega
  have h2 : 2<2^u := by omega
  obtain ⟨k1,hk1,z1,t1⟩ := RecipeSquareShapeTM2.encoded_shape hN hf v
  obtain ⟨s1,e1,hp1,hf1⟩ := halt_to_next shapeLayout Phase.shape
    (fun _ => .copies (RecipeGeometryShapeCopiesTM2.beginScan .first))
    RecipeSquareShapeTM2.machine machine (fun _ => rfl) t1
    (b := start A R I J v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have hshape (b : RecipeSquareShapeTM2.Bank) : s1 (.shape b)=
      RecipeSquareShapeTM2.owned A R [] S (bits u (r*r+r)) (bits u 3) (bits u (r*r+r+3))
        P P (bits u 1) (bits u (if r<1 then r else r-1)) (bits u (r-1)) b := by
    have h := congrFun hp1 b
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hc1 (b : RecipeGeometryShapeCopiesTM2.Bank) : s1 (.copies b)=[] :=
    hf1 _ (by intro k; exact Bank.noConfusion)
  have hl1 (c : Bool) (b : RecipeLabelTM2.Bank) :
      s1 (.label c b)=(start A R I J v).stk (.label c b) :=
    hf1 _ (by intro k; exact Bank.noConfusion)
  obtain ⟨k2,hk2,z2,t2⟩ := RecipeGeometryShapeCopiesTM2.encoded_copies u r (r*r) p z1
  obtain ⟨s2,e2,hp2,hf2⟩ := halt_to_next copiesLayout Phase.copies
    (fun _ => .row (RecipeLabelTM2.litStart .zero))
    RecipeGeometryShapeCopiesTM2.machine machine (fun _ => rfl) t2
    (b := ⟨some (.copies (RecipeGeometryShapeCopiesTM2.beginScan .first)),z1,s1⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]
      cases j <;> first | (change s1 (.shape _) = _; rw [hshape]; rfl) | (change s1 (.copies _) = _; rw [hc1]; rfl))
  have hcopies (b : RecipeGeometryShapeCopiesTM2.Bank) :
      s2 (copiesSlot b)=RecipeGeometryShapeCopiesTM2.owned R R R S S P P b := by
    have h := congrFun hp2 b
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hl2 (c : Bool) (b : RecipeLabelTM2.Bank) :
      s2 (.label c b)=s1 (.label c b) :=
    hf2 _ (by intro k; cases k <;> exact Bank.noConfusion)
  obtain ⟨kr,hkr,zr,ar,sr,tr,har⟩ :=
    RecipeLabelTM2.encoded_label hr hR hS hP (i.isLt.trans hN) h2 z2
  have hrow : Related (labelLayout false) Phase.row (fun _ => Phase.invalid)
      (RecipeLabelTM2.start R S P I z2) ⟨some (.row (RecipeLabelTM2.litStart .zero)),z2,s2⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [view _ (fun _ => rfl)]
    cases b
    case order => exact hcopies .rowOrder
    case square => exact hcopies .rowSquare
    case padding => exact hcopies .rowPad
    all_goals change s2 (.label false _) = _; rw [hl2,hl1]; rfl
  obtain ⟨d3,e3,hp3,hf3⟩ := link_active (labelLayout false) Phase.row (fun _ => .invalid)
    RecipeLabelTM2.machine (by intro p h; cases p <;> first | rfl | exact False.elim (h rfl))
    tr (by simp) hrow
  obtain ⟨l3,v3,s3⟩ := d3
  obtain ⟨el3,ev3,es3⟩ := hp3
  change l3=some (.row (.done ar)) at el3
  change v3=zr at ev3
  subst l3
  subst v3
  have nextstep : TM2.step machine ⟨some (.row (.done ar)),zr,s3⟩=
      some ⟨some (.col ar (RecipeLabelTM2.litStart .zero)),zr,s3⟩ := rfl
  have rowcol_disjoint (a b : RecipeLabelTM2.Bank) : labelSlot true a≠labelSlot false b := by
    cases a <;> cases b <;> simp [labelSlot]
  have hc3 (b : RecipeLabelTM2.Bank) : s3 (labelSlot true b)=s2 (labelSlot true b) :=
    hf3 _ (rowcol_disjoint b)
  obtain ⟨kc,hkc,zc,ac,sc,tc,hac⟩ :=
    RecipeLabelTM2.encoded_label hr hR hS hP (j.isLt.trans hN) h2 zr
  have hcol : Related (labelLayout true) (Phase.col ar) (fun _ => Phase.invalid)
      (RecipeLabelTM2.start R S P J zr) ⟨some (.col ar (RecipeLabelTM2.litStart .zero)),zr,s3⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [view _ (fun _ => rfl)]
    change s3 (labelSlot true b)=_
    rw [hc3]
    cases b
    case order => exact hcopies .colOrder
    case square => exact hcopies .colSquare
    case padding => exact hcopies .colPad
    all_goals change s2 (.label true _) = _; rw [hl2,hl1]; rfl
  obtain ⟨d4,e4,hp4,hf4⟩ := link_active (labelLayout true) (Phase.col ar) (fun _ => .invalid)
    RecipeLabelTM2.machine (by intro p h; cases p <;> first | rfl | exact False.elim (h rfl))
    tc (by simp) hcol
  obtain ⟨l4,v4,s4⟩ := d4
  obtain ⟨el4,ev4,es4⟩ := hp4
  change l4=some (.col ar (.done ac)) at el4
  change v4=zc at ev4
  subst l4
  subst v4
  have laststep : TM2.step machine ⟨some (.col ar (.done ac)),zc,s4⟩=
      some ⟨some (.done ar ac),zc,s4⟩ := rfl
  have hgame : s4 (.shape .order)=R := by
    have e4 : s4 (.shape .order)=s3 (.shape .order) :=
      hf4 (.shape .order) (by intro b; cases b <;> exact Bank.noConfusion)
    have e3 : s3 (.shape .order)=s2 (.shape .order) :=
      hf3 (.shape .order) (by intro b; cases b <;> first | exact Bank.noConfusion | decide)
    exact e4.trans (e3.trans (hcopies .game))
  have hrview : (fun b => s4 (labelSlot false b))=sr := by
    funext b
    have eq : s4 (labelSlot false b)=s3 (labelSlot false b) :=
      hf4 _ (fun k e => rowcol_disjoint k b e.symm)
    rw [eq]
    have h := congrFun es3 b
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hcview : (fun b => s4 (labelSlot true b))=sc := by
    funext b
    have h := congrFun es4 b
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hk : r-1+1=r := by omega
  let i' := i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm
  let j' := j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm
  have hri := RecipeNumberedAction.numbered_label i' (by rw [hk]) (by rwa [hk]) hP (i.isLt.trans hN) hS h2
  have hci := RecipeNumberedAction.numbered_label j' (by rw [hk]) (by rwa [hk]) hP (j.isLt.trans hN) hS h2
  rw [hk] at hri hci
  refine ⟨k1+k2+kr+1+kc+1,by unfold RecipeNumberedGeometryMachine.price; omega,
    zc,ar,ac,s4,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join e1 e2) e3) (ticks_one nextstep)) e4) (ticks_one laststep),hgame,?_,?_⟩
  · rw [rowAction,hrview,har]; exact congrArg (RecipeLabelMachine.encode u) hri
  · rw [colAction,hcview,hac]; exact congrArg (RecipeLabelMachine.encode u) hci

end Patience.Orders.Query.RecipeNumberedGeometryTM2
