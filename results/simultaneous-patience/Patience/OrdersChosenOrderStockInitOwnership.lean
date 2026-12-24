module
public import Patience.OrdersChosenOrderStockInitTM2
public import Patience.OrdersStartStockOwnership

/-! # Both physical exponent banks at the exact chosen-order startup
The selected dyadic count owner need not be returned as a control bit:
the original two banks can be read in their fixed order. The unused one
is physically empty at the same successful halt. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderStockInitTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

private theorem prefView (s : Stacks) (k : ChosenOrderStockFrameTM2.Bank) :
    project prefLayout s k=s (.inl (.inl k)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem chooseView (s : Stacks) (a : Bool) :
    project (chooseLayout a) s=project (ChosenOrderDepthTM2.childLayout a) (fun k => s (.inl k)) := rfl

private theorem chooseLevel (s : Stacks) (a b : Bool) :
    project (chooseLayout a) s (.inl b)=ChosenOrderDepthTM2.depthOut (fun k => s (.inl k)) a b := by
  cases a <;> cases b <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem chooseTemplate (s : Stacks) (a : Bool) :
    project (chooseLayout a) s ChosenOrderDepthTM2.templateKey=s (.inl oldTemplate) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem chooseCap (s : Stacks) (a : Bool) :
    project (chooseLayout a) s ChosenOrderDepthTM2.capKey=s (.inl oldCap) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem initialize_prepared (s : Stacks) (a b : Bool) (u : List Unit) (t cap : List Bool) (v : Register)
    (hl : ChosenOrderDepthTM2.depthOut (fun k => s (.inl k)) a b=u)
    (ht : s (.inl oldTemplate)=t) (hc : s (.inl oldCap)=cap) (hf : ∀ k,s (.inr k)=[]) :
    project (initializeLayout a b) s=(StartStockTM2.input u t cap v).stk := by
  funext k
  cases k with
  | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
  | inl k =>
    cases k with
    | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
    | inl k =>
      cases k with
      | inr k =>
        cases k with
        | cap => change List.map id (s (.inl oldCap))=cap;rw [List.map_id_fun];exact hc
        | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
      | inl k =>
        cases k with
        | inr k =>
          cases k with
          | remaining => cases a <;> cases b <;> (change List.map id _=u;rw [List.map_id_fun];exact hl)
          | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
        | inl k =>
          cases k with
          | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
          | inl k =>
            cases k with
            | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
            | inl k =>
              cases k with
              | inl k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
              | inr k =>
                cases k with
                | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
                | inl k =>
                  cases k with
                  | src => change List.map id (s (.inl oldTemplate))=t;rw [List.map_id_fun];exact ht
                  | _ => change List.map id (s (.inr _))=[];rw [hf];rfl

private theorem choose_prepared (s : ChosenOrderDepthTM2.Stacks) (a : Bool) (u : List Unit) (t cap : List Bool) (v : Register)
    (hl : ChosenOrderDepthTM2.depthOut s a a=u) (ht : s (.inl ChosenOrderDepthTM2.oldTemplate)=t) (hc : s (.inl ChosenOrderDepthTM2.oldCap)=cap)
    (hf : ∀ k : ChosenOrderDepthTM2.Child, s (.inr k)=[]) :
    project (ChosenOrderDepthTM2.childLayout a) s=(RecipeStockChooserTM2.initial a u t cap v).stk := by
  funext k
  cases k with
  | inl k =>
    cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];first | exact hl | exact hf _)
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
                | src => change List.map id (s (.inl ChosenOrderDepthTM2.oldTemplate))=t;rw [List.map_id_fun];exact ht
                | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
              | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
          | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
        | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
      | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
    | inr k =>
      cases k with
      | cap => change List.map id (s (.inl ChosenOrderDepthTM2.oldCap))=cap;rw [List.map_id_fun];exact hc
      | _ => change List.map id (s (.inr _))=[];rw [hf];rfl

private theorem stock_price_mono {w L w' L' : ℕ} (hw : w≤w') (hL : L≤L') :
    stockPolynomial w L≤stockPolynomial w' L' := by
  unfold stockPolynomial RecipeReserveTM2.levelMajorant RecipePowerMachine.localPrice
    StartStockQuotientTailTM2.price StartStockLogTailTM2.price RecipeLogTM2.parsedLogPrice
    RecipeLogTM2.localPrice StartStockDyadicTM2.price RecipeBinaryToUnaryMachine.price
    StartStockDyadicTailTM2.price RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
  gcongr
  unfold RecipePowerMachine.localPrice
  gcongr

private theorem chooser_price_mono {w L w' L' : ℕ} (hw : w≤w') (hL : L≤L') :
    RecipeStockChooserTM2.price w L L≤RecipeStockChooserTM2.price w' L' L' := by
  unfold RecipeStockChooserTM2.price RecipeStockChooserTM2.attempt RecipeReserveTM2.levelMajorant
    RecipePowerMachine.localPrice RecipeStockTestTailTM2.price
  gcongr

theorem encoded_stock_init_owned {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    let W := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    ∃ k≤widthTicks A w, ∃ s' : Stacks, ∃ c d : Bool,
      Ticks (TM2.step (machine A)) k (input (bits w R)) ⟨none,some d,s'⟩ ∧
      retainedDepth s'=List.replicate D () ∧ productOut s' d=bits W (2^E) ∧
      exponentOut s' c=List.replicate E () ∧ exponentOut s' (!c)=[] ∧
      s' (.inl oldTemplate)=List.replicate W false ∧ s' (.inl oldCap)=bits W R := by
  intro L W D E
  let cap := bits W R
  let t := List.replicate W false
  let u := List.replicate L ()
  let cut := List.replicate D ()
  obtain ⟨i,hi,s,a,hI,hL,hT,hR'⟩ := ChosenOrderStockFrameTM2.encoded_stock_frame (A := A) hR
  have h0 : Related prefLayout Phase.pref (fun r => .choose (r.getD false) (.ready (r.getD false)))
      (ChosenOrderStockFrameTM2.input (bits w R)) (input (bits w R)) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prefView]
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
  obtain ⟨p,hP,hV,hF⟩ := halt_to_next prefLayout Phase.pref
    (fun r => .choose (r.getD false) (.ready (r.getD false)))
    (ChosenOrderStockFrameTM2.machine A) (machine A) (fun _ => rfl) hI h0
  have hv (k : ChosenOrderStockFrameTM2.Bank) : p (.inl (.inl k))=s k := by
    have e := congrFun hV k
    rwa [prefView] at e
  have hl : ChosenOrderDepthTM2.depthOut (fun k => p (.inl k)) a a=u := by
    cases a <;> exact (hv _).trans hL
  obtain ⟨j,hj,b,hJ⟩ := RecipeStockChooserTM2.encoded_depth A R t (List.length_replicate ..) a (some a)
  have h1 : Related (chooseLayout a) (Phase.choose a) (launch a)
      (RecipeStockChooserTM2.initial a u t cap (some a))
      (⟨some (.choose a (.ready a)),some a,p⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    rw [chooseView]
    exact choose_prepared (fun k => p (.inl k)) a u t cap _ hl ((hv _).trans hT) ((hv _).trans hR')
      (fun k => hF _ (by intro j e;cases e))
  obtain ⟨s',hS,hQ,hG⟩ := halt_to_next (chooseLayout a) (Phase.choose a) (launch a)
    RecipeStockChooserTM2.machine (machine A) (fun _ => rfl) hJ h1
  have hDepth : ChosenOrderDepthTM2.depthOut (fun j => s' (.inl j)) a b=cut := by
    have e := congrFun hQ (Sum.inl b)
    rw [chooseLevel] at e
    simpa only [RecipeStockChooserTM2.owned,eq_self,ite_true] using e
  have hTemplate : s' (.inl oldTemplate)=t := by
    have e := congrFun hQ ChosenOrderDepthTM2.templateKey
    rwa [chooseTemplate] at e
  have hCap : s' (.inl oldCap)=cap := by
    have e := congrFun hQ ChosenOrderDepthTM2.capKey
    rwa [chooseCap] at e
  have hFresh (j : Child) : s' (.inr j)=[] :=
    (hG _ (by intro k eq;cases eq)).trans (hF _ (by intro k eq;cases eq))
  have h2 : Related (initializeLayout a b) (Phase.initStock a b) (fun _ => .done a b)
      (StartStockTM2.input cut t cap (some b))
      (⟨some (.initStock a b (.log (.prev (.reserve .ready)))),some b,s'⟩ : Cfg) :=
    ⟨rfl,rfl,initialize_prepared s' a b cut t cap _ hDepth hTemplate hCap hFresh⟩
  have hD : D≤L := by
    exact Nat.findGreatest_le _
  have hRfit : R<2^W := capWidth L R
  have hStock := reserveCode_width 0 D L (by simpa only [Nat.zero_add] using hD)
  rw [reserveCode_val,reserve_zero] at hStock
  have hs : stock D<2^W := hStock.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  have hTwo : 2<2^W := by
    have hw : 2≤W := by unfold W Patience.Orders.Binary.W;omega
    exact (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨k,hk,g,c,d,hK,hProduct,hC,hEmpty,hLevel,hTemp,hCap'⟩ :=
    StartStockTM2.encoded_start_owned D R t (List.length_replicate ..) hTwo hRfit hs (some b)
  obtain ⟨f,hX,hZ,_⟩ := halt_to_next (initializeLayout a b) (Phase.initStock a b) (fun _ => .done a b)
    StartStockTM2.machine (machine A) (fun _ => rfl) hK h2
  have hOut : productOut f d=bits W (2^E) := by
    cases d with
    | false =>
      have e := congrFun hZ (.inr (.inr (.inr (.inr (.inl .a0)))))
      change List.map id _=StartStockTM2.powerOut g false at e
      rw [List.map_id_fun] at e;exact e.trans hProduct
    | true =>
      have e := congrFun hZ (.inr (.inr (.inr (.inr (.inl .a1)))))
      change List.map id _=StartStockTM2.powerOut g true at e
      rw [List.map_id_fun] at e;exact e.trans hProduct
  have hExp : exponentOut f c=List.replicate E () := by
    cases c with
    | false =>
      have e := congrFun hZ (.inr (.inl .a0))
      change List.map id _=StartStockTM2.exponentOut g false at e
      rw [List.map_id_fun] at e;exact e.trans hC
    | true =>
      have e := congrFun hZ (.inr (.inl .a1))
      change List.map id _=StartStockTM2.exponentOut g true at e
      rw [List.map_id_fun] at e;exact e.trans hC
  have hOther : exponentOut f (!c)=[] := by
    cases c with
    | false =>
      have e := congrFun hZ (.inr (.inl .a1))
      change List.map id _=StartStockTM2.exponentOut g true at e
      rw [List.map_id_fun] at e
      exact e.trans hEmpty
    | true =>
      have e := congrFun hZ (.inr (.inl .a0))
      change List.map id _=StartStockTM2.exponentOut g false at e
      rw [List.map_id_fun] at e
      exact e.trans hEmpty
  have hKeep : retainedDepth f=cut := by
    have e := congrFun hZ levelKey
    change List.map id _=g levelKey at e
    rw [List.map_id_fun] at e
    exact e.trans hLevel
  have hTemp' : f (.inl oldTemplate)=t := by
    have e := congrFun hZ templateKey
    change List.map id _=g templateKey at e
    rw [List.map_id_fun] at e
    exact e.trans hTemp
  have hCap'' : f (.inl oldCap)=cap := by
    have e := congrFun hZ capKey
    change List.map id _=g capKey at e
    rw [List.map_id_fun] at e
    exact e.trans hCap'
  have stop : Ticks (TM2.step (machine A)) 1 ⟨some (.done a b),some d,f⟩ ⟨none,some d,f⟩ := ticks_one rfl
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
  have hj' := hj.trans (chooser_price_mono hWide hUpper)
  have hk' := hk.trans ((stock_price_le W D L hD).trans (stock_price_mono hWide hUpper))
  have hPS := ticks_join hP hS
  have hPX := ticks_join hPS hX
  have hPrice : i+j+k+1≤widthTicks A w := by
    unfold widthTicks ChosenOrderDepthTM2.widthTicks
    change i+j+k+1≤ChosenOrderStockFrameTM2.widthTicks A w+
      RecipeStockChooserTM2.price (96*upper^2+w+1+13) upper upper+1+
      stockPolynomial (96*upper^2+w+1+13) upper+1
    omega
  exact ⟨i+j+k+1,hPrice,f,c,d,ticks_join hPX stop,hKeep,hOut,hExp,hOther,hTemp',hCap''⟩


/-- Fixed physical bank order, with no existential selector supplied to the caller. -/
theorem encoded_stock_init_both {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    let W := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    ∃ k≤widthTicks A w, ∃ s' : Stacks, ∃ d : Bool,
      Ticks (TM2.step (machine A)) k (input (bits w R)) ⟨none,some d,s'⟩ ∧
      retainedDepth s'=List.replicate D () ∧ productOut s' d=bits W (2^E) ∧
      exponentOut s' false++exponentOut s' true=List.replicate E () ∧
      (exponentOut s' false=[] ∨ exponentOut s' true=[]) ∧
      s' (.inl oldTemplate)=List.replicate W false ∧ s' (.inl oldCap)=bits W R := by
  intro L W D E
  obtain ⟨k,hk,s,c,d,h,hD,hP,hC,hOther,hT,hR'⟩ := encoded_stock_init_owned (A := A) hR
  refine ⟨k,hk,s,d,h,hD,hP,?_,?_,hT,hR'⟩
  · cases c <;> simp_all <;> rfl
  · cases c
    · exact Or.inr hOther
    · exact Or.inl hOther

theorem exponent_both_empty_iff (s : Stacks) (E : ℕ)
    (h : exponentOut s false++exponentOut s true=List.replicate E ()) :
    (exponentOut s false=[] ∧ exponentOut s true=[]) ↔ E=0 := by
  constructor
  · intro ⟨h0,h1⟩
    have e := congrArg List.length h
    simp [h0,h1] at e
    omega
  · intro e
    subst E
    simpa only [List.replicate_zero,List.append_eq_nil_iff] using h

end Patience.Orders.Query.ChosenOrderStockInitTM2
