module
public import Patience.OrdersChosenOrderStockFrameTM2
public import Patience.OrdersRecipeStockChooserTM2

/-! # Full original stock depth directly from packed binary R
Pass the actual physically selected unary owner and the actual cap
and template at the prepared-frame boundary; all chooser scratch is
fresh. This computes depth, not the final chosen order. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderDepthTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := ChosenOrderStockFrameTM2.Bank
abbrev Child := RecipeStockChooserTM2.Bank
abbrev Bank := Prev ⊕ Child
abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderStockFrameTM2.Alphabet k
  | .inr k => RecipeStockChooserTM2.Alphabet k

abbrev Register := ChosenOrderStockFrameTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | prev (q : ChosenOrderStockFrameTM2.Phase)
  | choose (a : Bool) (q : RecipeStockChooserTM2.Phase)
  | done

instance : Inhabited Phase := ⟨.prev default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def oldLevel (a : Bool) : Prev := if a then .inr (.decode .a1) else .inr (.decode .a0)
def oldCap : Prev := .inr (.frame .out)
def oldTemplate : Prev := .inr (.frame .template)

def capKey : Child := .inr (.inr .cap)
def templateKey : Child := .inr (.inl (.inl RecipeReserveDescentTM2.templateKey))

def home (a : Bool) (k : Child) : Σ j : Bank, RecipeStockChooserTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl b => if a=b then ⟨.inl (oldLevel a),by cases a <;> exact Equiv.refl Unit⟩
      else ⟨.inr (.inl b),Equiv.refl Unit⟩
  | .inr (.inr .cap) => ⟨.inl oldCap,Equiv.refl Bool⟩
  | .inr (.inl (.inl (.inl (.inl (.inr (.inl .src)))))) => ⟨.inl oldTemplate,Equiv.refl Bool⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (a : Bool) (k : Child) : Bank := (home a k).1

private theorem slot_cases (a : Bool) (k : Child) :
    slot a k=if k=.inl a then .inl (oldLevel a) else if k=capKey then .inl oldCap
      else if k=templateKey then .inl oldTemplate else .inr k := by
  cases k with
  | inl k => cases a <;> cases k <;> rfl
  | inr k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k =>
            cases k with
            | inl k => cases k <;> rfl
            | inr k => cases k with | inl k => cases k <;> rfl | inr k => rfl
          | inr k => cases k <;> rfl
        | inr k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl

theorem slots_injective (a : Bool) : Injective (slot a) := by
  intro k l e
  rw [slot_cases,slot_cases] at e
  by_cases hk : k=.inl a <;> by_cases hl : l=.inl a <;>
    by_cases hc : k=capKey <;> by_cases hd : l=capKey <;>
    by_cases ht : k=templateKey <;> by_cases hs : l=templateKey <;>
    simp_all only [ite_true,ite_false,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  all_goals cases a <;> simp_all [oldLevel,oldCap,oldTemplate,capKey,templateKey]

def prevLayout : Layout ChosenOrderStockFrameTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def childLayout (a : Bool) : Layout RecipeStockChooserTM2.Alphabet Alphabet :=
  ⟨⟨slot a,slots_injective a⟩,fun k => (home a k).2⟩

def machine (A : ℕ) : Phase → Stmt
  | .prev q => relocate prevLayout Phase.prev (fun r => .choose (r.getD false) (.ready (r.getD false)))
      (ChosenOrderStockFrameTM2.machine A q)
  | .choose a q => relocate (childLayout a) (Phase.choose a) (fun _ => .done)
      (RecipeStockChooserTM2.machine q)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl (.inl (.inl (.inl (.inl (.inl .original)))))) bs

theorem stack_calls (A : ℕ) (q : Phase) : stackCalls (machine A q)≤max (A+1) 2 := by
  cases q with
  | prev q => rw [machine,relocate_calls];exact ChosenOrderStockFrameTM2.stack_calls A q
  | choose a q =>
    rw [machine,relocate_calls]
    exact (RecipeStockChooserTM2.stack_calls q).trans (by omega)
  | done => exact Nat.zero_le _

private theorem prevView (s : Stacks) (k : Prev) : project prevLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def depthOut (s : Stacks) (start finish : Bool) : List Unit :=
  if start=finish then
    if start then s (.inl (.inr (.decode .a1))) else s (.inl (.inr (.decode .a0)))
  else s (.inr (.inl finish))

private theorem depthView (s : Stacks) (start finish : Bool) :
    project (childLayout start) s (.inl finish)=depthOut s start finish := by
  cases start <;> cases finish <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem prepared (s : Stacks) (a : Bool) (u : List Unit) (t cap : List Bool) (v : Register)
    (hl : depthOut s a a=u) (ht : s (.inl oldTemplate)=t) (hc : s (.inl oldCap)=cap)
    (hf : ∀ k, s (.inr k)=[]) :
    project (childLayout a) s=(RecipeStockChooserTM2.initial a u t cap v).stk := by
  funext k
  cases k with
  | inl k =>
    rw [depthView]
    cases a <;> cases k <;> first | exact hl | exact hf _
  | inr k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k =>
            cases k with
            | inl k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
            | inr k =>
              cases k with
              | inl k =>
                cases k with
                | src => change List.map id (s (.inl oldTemplate))=t;rw [List.map_id_fun];exact ht
                | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
              | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
          | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
        | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
      | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
    | inr k =>
      cases k with
      | cap => change List.map id (s (.inl oldCap))=cap;rw [List.map_id_fun];exact hc
      | _ => change List.map id (s (.inr _))=[];rw [hf];rfl

def widthTicks (A w : ℕ) :=
  let L := (w+1)^(A+1)
  let W := 96*L^2+w+1+13
  ChosenOrderStockFrameTM2.widthTicks A w+RecipeStockChooserTM2.price W L L+1

private theorem depth_price_mono {w L w' L' : ℕ} (hw : w≤w') (hL : L≤L') :
    RecipeStockChooserTM2.price w L L≤RecipeStockChooserTM2.price w' L' L' := by
  unfold RecipeStockChooserTM2.price RecipeStockChooserTM2.attempt RecipeReserveTM2.levelMajorant
    RecipePowerMachine.localPrice RecipeStockTestTailTM2.price
  gcongr

theorem encoded_depth {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    let W := W L R
    ∃ k≤widthTicks A w, ∃ s' : Stacks, ∃ a b,
      Ticks (TM2.step (machine A)) k (input (bits w R)) ⟨none,some b,s'⟩ ∧
      depthOut s' a b=List.replicate (depth A R) () ∧
      s' (.inl oldTemplate)=List.replicate W false ∧ s' (.inl oldCap)=bits W R := by
  intro L W
  let cap := bits W R
  let t := List.replicate W false
  let u := List.replicate L ()
  obtain ⟨i,hi,s,a,hI,hL,hT,hR'⟩ := ChosenOrderStockFrameTM2.encoded_stock_frame (A := A) hR
  have h0 : Related prevLayout Phase.prev (fun r => .choose (r.getD false) (.ready (r.getD false)))
      (ChosenOrderStockFrameTM2.input (bits w R)) (input (bits w R)) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prevView]
    cases k with
    | inr k => rfl
    | inl k =>
      cases k with
      | inr k => rfl
      | inl k =>
        cases k with
        | inr k => cases k <;> rfl
        | inl k =>
          cases k with
          | inr k => cases k <;> rfl
          | inl k =>
            cases k with
            | inr k => cases k <;> rfl
            | inl k => cases k <;> rfl
  obtain ⟨p,hP,hV,hF⟩ := halt_to_next prevLayout Phase.prev
    (fun r => .choose (r.getD false) (.ready (r.getD false)))
    (ChosenOrderStockFrameTM2.machine A) (machine A) (fun _ => rfl) hI h0
  have hv (k : Prev) : p (.inl k)=s k := by have e := congrFun hV k; rwa [prevView] at e
  have hl : depthOut p a a=u := by
    cases a
    · exact (hv _).trans hL
    · exact (hv _).trans hL
  obtain ⟨j,hj,b,hJ⟩ := RecipeStockChooserTM2.encoded_depth A R t (List.length_replicate ..) a (some a)
  have h1 : Related (childLayout a) (Phase.choose a) (fun _ => .done)
      (RecipeStockChooserTM2.initial a u t cap (some a))
      (⟨some (.choose a (.ready a)),some a,p⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    exact prepared p a u t cap _ hl ((hv _).trans hT) ((hv _).trans hR')
      (fun k => hF _ (by intro j e;cases e))
  obtain ⟨f,hX,hQ,_⟩ := halt_to_next (childLayout a) (Phase.choose a) (fun _ => .done)
    RecipeStockChooserTM2.machine (machine A) (fun _ => rfl) hJ h1
  have hOut : depthOut f a b=List.replicate (depth A R) () := by
    have e := congrFun hQ (Sum.inl b)
    rw [depthView] at e
    simpa only [RecipeStockChooserTM2.owned,eq_self,ite_true] using e
  have hTemp : f (.inl oldTemplate)=t := by
    have e := congrFun hQ templateKey
    change List.map id (f (.inl oldTemplate))=t at e
    rwa [List.map_id_fun] at e
  have hCap : f (.inl oldCap)=cap := by
    have e := congrFun hQ capKey
    change List.map id (f (.inl oldCap))=cap at e
    rwa [List.map_id_fun] at e
  have stop : Ticks (TM2.step (machine A)) 1 ⟨some .done,some b,f⟩ ⟨none,some b,f⟩ := ticks_one rfl
  have hLen : inputLength R≤w+1 := by
    by_cases hz : R=0
    · subst R; exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  let upper := (w+1)^(A+1)
  have hUpper : L≤upper := (levels_poly_bits A R).trans (Nat.pow_le_pow_left hLen _)
  have hWide : W≤96*upper^2+w+1+13 := by
    have hSquare := Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left hUpper 2)
    unfold W Patience.Orders.Binary.W
    omega
  have hBound := hj.trans (depth_price_mono hWide hUpper)
  have hY := ticks_join hP hX
  exact ⟨i+j+1,Nat.add_le_add_right (Nat.add_le_add hi hBound) 1,f,a,b,ticks_join hY stop,hOut,hTemp,hCap⟩

end Patience.Orders.Query.ChosenOrderDepthTM2
