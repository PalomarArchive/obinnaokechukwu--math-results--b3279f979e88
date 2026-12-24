module
public import Patience.OrdersRecipeReserveDescentLinkTM2
public import Patience.OrdersRecipeReserveUnwindTM2
public import Patience.OrdersRecipeReserveMachine

/-! # Literal standard finite-stack reserveCode traversal
The descent and unwind share the same owned physical ternary stack.
The right result changes sides only after the original unwind drained
its earlier right word. Other bank addresses are fixed and finite. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Desc := RecipeReserveDescentTM2.Bank

inductive Work | remaining | depth | a0 | a1 | litSave | litRev
  | left | wireSave | reverse | mulSave | packet | inner (k : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Bank := Desc ⊕ Work
abbrev Alphabet : Bank → Type
  | .inl k => RecipeReserveDescentTM2.Alphabet k
  | .inr .remaining | .inr .depth => Unit
  | .inr _ => Bool

abbrev Register := RecipeReserveDescentTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | ready
  | desc (q : RecipeReserveDescentTM2.Phase)
  | bumpLevel | bumpDepth
  | lit (q : SpanWordTransformTM2.Phase)
  | back (a : Bool)
  | unwind (a : Bool) (q : RecipeReserveUnwindTM2.Phase)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def descLayout : Layout RecipeReserveDescentTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .inl RecipeReserveDescentTM2.templateKey
  | .save => .inr .litSave
  | .rev => .inr .litRev
  | .out => .inr .a0

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro k l h;cases k <;> cases l <;> simp_all [litSlot]⟩,
    fun k => match k with | .src | .save | .rev | .out => Equiv.refl Bool⟩

def unwindSlot (a : Bool) : RecipeReserveUnwindTM2.Bank → Bank
  | .stack => .inl RecipeReserveDescentTM2.stackKey
  | .right => if a then .inr .a1 else .inr .a0
  | .out => if a then .inr .a0 else .inr .a1
  | .left => .inr .left | .wireSave => .inr .wireSave | .rev => .inr .reverse
  | .mulSave => .inr .mulSave | .packet => .inr .packet | .inner k => .inr (.inner k)

def unwindLayout (a : Bool) : Layout RecipeReserveUnwindTM2.Alphabet Alphabet :=
  ⟨⟨unwindSlot a,by intro k l h;cases a <;> cases k <;> cases l <;> simp_all [unwindSlot]⟩,
    fun k => match k with
      | .stack => Equiv.refl (Option Bool)
      | .right | .out => by cases a <;> exact Equiv.refl Bool
      | .left | .wireSave | .rev | .mulSave | .packet | .inner _ => Equiv.refl Bool⟩

def unitRead (_ : Register) (x : Option Unit) : Register := x.map (fun _ => false)

def machine : Phase → Stmt
  | .ready => .pop (.inr .remaining) unitRead
      (.goto (fun | some _ => .desc (.node (.prev (.pref (.seed false))))
                  | none => .lit (.take (.literal 1))))
  | .desc q => relocate descLayout Phase.desc (fun _ => .bumpLevel) (RecipeReserveDescentTM2.machine q)
  | .bumpLevel => .push (.inl RecipeReserveDescentTM2.levelKey) (fun _ => ()) (.goto (fun _ => .bumpDepth))
  | .bumpDepth => .push (.inr .depth) (fun _ => ()) (.goto (fun _ => .ready))
  | .lit q => relocate litLayout Phase.lit (fun _ => .back false) (SpanWordTransformTM2.machine q)
  | .back a => .pop (.inr .depth) unitRead
      (.goto (fun | some _ => .unwind a (.frame .readStack) | none => .done a))
  | .unwind a q => relocate (unwindLayout a) (Phase.unwind a) (fun _ => .back (!a))
      (RecipeReserveUnwindTM2.machine q)
  | .done a => .load (fun _ => some a) .halt

def frame (j : List Unit) (t : List Bool) (tail : List (Option Bool))
    (remain depth : List Unit) (a : Bool) (acc : List Bool) : Stacks
  | .inl k => RecipeReserveDescentTM2.clean j t tail k
  | .inr .remaining => remain
  | .inr .depth => depth
  | .inr .a0 => if a then [] else acc
  | .inr .a1 => if a then acc else []
  | .inr _ => []

def initial (j n : ℕ) (t : List Bool) (v : Register) : Cfg :=
  ⟨some .ready,v,frame (List.replicate j ()) t [] (List.replicate n ()) [] false []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | desc q => rw [machine,relocate_calls];exact RecipeReserveDescentTM2.stack_calls q
  | lit q => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls q
  | unwind a q => rw [machine,relocate_calls];exact RecipeReserveUnwindTM2.stack_calls q
  | ready | bumpLevel | bumpDepth | back => exact le_rfl
  | done => exact Nat.zero_le _

private theorem descView (s : Stacks) (k : Desc) : project descLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem litView (s : Stacks) (k : SpanWordTransformTM2.Bank) :
    project litLayout s k=(match k with
      | .src => s (.inl RecipeReserveDescentTM2.templateKey)
      | .save => s (.inr .litSave) | .rev => s (.inr .litRev) | .out => s (.inr .a0)) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem unwindView (s : Stacks) (a : Bool) (b : RecipeReserveUnwindTM2.Bank) :
    project (unwindLayout a) s b=(match b with
      | .stack => s (.inl RecipeReserveDescentTM2.stackKey)
      | .right => if a then s (.inr .a1) else s (.inr .a0)
      | .out => if a then s (.inr .a0) else s (.inr .a1)
      | .left => s (.inr .left) | .wireSave => s (.inr .wireSave)
      | .rev => s (.inr .reverse) | .mulSave => s (.inr .mulSave)
      | .packet => s (.inr .packet) | .inner k => s (.inr (.inner k))) := by
  cases a <;> cases b <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

theorem descend_one {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (remain depth : List Unit) (tail : List (Option Bool)) (hf : baseFactor j^12<2^w) (v : Register) :
    ∃ n≤RecipeReserveDescentTM2.price j w+3,
      Ticks (TM2.step machine) n ⟨some .ready,v,frame (List.replicate j ()) t tail (()::remain) depth false []⟩
        ⟨some .ready,none,frame (List.replicate (j+1) ()) t
          (RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail) remain (()::depth) false []⟩ := by
  let u := List.replicate j ()
  let stack := RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail
  let q := frame u t tail remain depth false []
  have step : TM2.step machine ⟨some .ready,v,frame u t tail (()::remain) depth false []⟩=
      some ⟨some (.desc (.node (.prev (.pref (.seed false))))),some false,q⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k;cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl
  have h0 : Related descLayout Phase.desc (fun _ => .bumpLevel)
      (RecipeReserveDescentTM2.initial u t tail (some false))
      (⟨some (.desc (.node (.prev (.pref (.seed false))))),some false,q⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [descView]
    unfold q frame RecipeReserveDescentTM2.initial RecipeReserveNodeTM2.initial RecipeReserveDescentTM2.clean
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k => cases k <;> rfl
        | inr k => cases k with | inl k => cases k <;> rfl | inr k => rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl
  obtain ⟨n,hn,hN⟩ := RecipeReserveDescentTM2.encoded_descent t ht tail hf (some false)
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next descLayout Phase.desc (fun _ => .bumpLevel)
    RecipeReserveDescentTM2.machine machine (fun _ => rfl) hN h0
  have hFrame : s=frame u t stack remain depth false [] := by
    funext k
    cases k with
    | inl k => have e := congrFun hP k; rwa [descView] at e
    | inr k =>
      have ne : ∀ z, (Sum.inr k : Bank)≠descLayout.slot z := by
        intro z eq; cases eq
      have e := hF (.inr k) ne
      cases k <;> exact e
  rw [hFrame] at hS
  have stepL : TM2.step machine ⟨some .bumpLevel,none,frame u t stack remain depth false []⟩=
      some ⟨some .bumpDepth,none,frame (()::u) t stack remain depth false []⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with
    | inr k => cases k <;> rfl
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k => cases k <;> rfl
          | inr k =>
            cases k with
            | inl k => cases k <;> rfl
            | inr k => rfl
        | inr k => cases k <;> rfl
      | inr k => cases k <;> rfl
  have stepD : TM2.step machine ⟨some .bumpDepth,none,frame (()::u) t stack remain depth false []⟩=
      some ⟨some .ready,none,frame (()::u) t stack remain (()::depth) false []⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl
  have hT : Ticks (TM2.step machine) 2 ⟨some .bumpLevel,none,frame u t stack remain depth false []⟩
      ⟨some .ready,none,frame (()::u) t stack remain (()::depth) false []⟩ := .cons stepL (ticks_one stepD)
  exact ⟨_,by omega,.cons step (ticks_join hS hT)⟩

theorem seed_return (j depth : List Unit) (t : List Bool) (tail : List (Option Bool)) (v : Register) :
    ∃ n≤7*t.length+5, ∃ z,
      Ticks (TM2.step machine) n ⟨some .ready,v,frame j t tail [] depth false []⟩
        ⟨some (.back false),z,frame j t tail [] depth false (bits t.length 1)⟩ := by
  let s := frame j t tail [] depth false []
  have step : TM2.step machine ⟨some .ready,v,s⟩=
      some ⟨some (.lit (.take (.literal 1))),none,s⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with | inl k => rfl | inr k => cases k <;> rfl
  obtain ⟨n,hn,z,hN⟩ := SpanWordTransformTM2.encoded_literal 1 t none
  have h0 : Related litLayout Phase.lit (fun _ => .back false)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 1) t) none)
      (⟨some (.lit (.take (.literal 1))),none,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [litView]; cases k <;> rfl
  obtain ⟨f,hF,hQ,hG⟩ := halt_to_next litLayout Phase.lit (fun _ => .back false)
    SpanWordTransformTM2.machine machine (fun _ => rfl) hN h0
  have eq : f=frame j t tail [] depth false (bits t.length 1) := by
    funext k
    cases k with
    | inl k =>
      by_cases h : k=RecipeReserveDescentTM2.templateKey
      · subst k
        have e := congrFun hQ SpanWordTransformTM2.Bank.src; rwa [litView] at e
      · exact hG _ (by intro j;cases j <;> intro e <;> first | exact h (Sum.inl_injective e) | cases e)
    | inr k =>
      cases k with
      | litSave => have e := congrFun hQ SpanWordTransformTM2.Bank.save; rwa [litView] at e
      | litRev => have e := congrFun hQ SpanWordTransformTM2.Bank.rev; rwa [litView] at e
      | a0 => have e := congrFun hQ SpanWordTransformTM2.Bank.out; rwa [litView] at e
      | _ => exact hG _ (by intro j;cases j <;> intro eq <;> cases eq)
  rw [eq] at hF
  exact ⟨_,by omega,z,.cons step hF⟩

theorem unwind_one {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w)
    (j : List Unit) (t : List Bool) (tail : List (Option Bool)) (d : List Unit)
    (a : Bool) (v : Register) :
    ∃ n≤RecipeReserveUnwindTM2.price w+1, Ticks (TM2.step machine) n
      ⟨some (.back a),v,frame j t (RecipeReserveReturnStack.frame (bits w x) tail) [] (()::d) a (bits w y)⟩
      ⟨some (.back (!a)),none,frame j t tail [] d (!a) (bits w (x*y))⟩ := by
  let s := RecipeReserveReturnStack.frame (bits w x) tail
  let acc := bits w y
  let out := bits w (x*y)
  let frm := frame j t s [] d a acc
  have step : TM2.step machine ⟨some (.back a),v,frame j t s [] (()::d) a acc⟩=
      some ⟨some (.unwind a (.frame .readStack)),some false,frm⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with | inl k => rfl | inr k => cases k <;> rfl
  have h0 : Related (unwindLayout a) (Phase.unwind a) (fun _ => .back (!a))
      (RecipeReserveUnwindTM2.input acc s (some false))
      (⟨some (.unwind a (.frame .readStack)),some false,frm⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [unwindView];cases a <;> cases k <;> rfl
  obtain ⟨n,hn,hN⟩ := RecipeReserveUnwindTM2.encoded_unwind hx hy hxy tail (some false)
  obtain ⟨f,hF,hQ,hG⟩ := halt_to_next (unwindLayout a) (Phase.unwind a) (fun _ => .back (!a))
    RecipeReserveUnwindTM2.machine machine (fun _ => rfl) hN h0
  have eq : f=frame j t tail [] d (!a) out := by
    funext k
    cases k with
    | inl k =>
      by_cases h : k=RecipeReserveDescentTM2.stackKey
      · subst k
        have e := congrFun hQ RecipeReserveUnwindTM2.Bank.stack; rwa [unwindView] at e
      · have ne : ∀ l, (Sum.inl k : Bank)≠(unwindLayout a).slot l := by
          intro l;cases a <;> cases l <;> intro e <;>
            first | exact h (Sum.inl_injective e) | cases e
        have hSame : frm (.inl k)=frame j t tail [] d (!a) out (.inl k) := by
          cases k with
          | inl k =>
            cases k with
            | inl k =>
              cases k with
              | inl k => cases k <;> rfl
              | inr k =>
                cases k with
                | inl k => cases k <;> rfl
                | inr k => rfl
            | inr k => cases k <;> rfl
          | inr k =>
            cases k with
            | inl k => rfl
            | inr k => cases k; exact False.elim (h rfl)
        exact (hG _ ne).trans hSame
    | inr k =>
      cases k with
      | a0 =>
        cases a with
        | false => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.right; rwa [unwindView] at e
        | true => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.out; rwa [unwindView] at e
      | a1 =>
        cases a with
        | false => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.out; rwa [unwindView] at e
        | true => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.right; rwa [unwindView] at e
      | left => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.left; rwa [unwindView] at e
      | wireSave => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.wireSave; rwa [unwindView] at e
      | reverse => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.rev; rwa [unwindView] at e
      | mulSave => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.mulSave; rwa [unwindView] at e
      | packet => have e := congrFun hQ RecipeReserveUnwindTM2.Bank.packet; rwa [unwindView] at e
      | inner l => have e := congrFun hQ (RecipeReserveUnwindTM2.Bank.inner l); rwa [unwindView] at e
      | _ => exact hG _ (by intro j;cases a <;> cases j <;> intro eq <;> cases eq)
  rw [eq] at hF
  exact ⟨n+1,Nat.add_le_add_right hn 1,.cons step hF⟩

def slicePrice (w : ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 7*w+5
  | n+1 => RecipeReserveDescentTM2.price j w+3+slicePrice w (j+1) n+RecipeReserveUnwindTM2.price w+1

theorem encoded_reserve_slice {w : ℕ} (t : List Bool) (ht : t.length=w) (j n : ℕ)
    (depth : List Unit) (tail : List (Option Bool)) (v : Register)
    (hf : reserve j n<2^w) :
    ∃ k≤slicePrice w j n, ∃ a z,
      Ticks (TM2.step machine) k
        ⟨some .ready,v,frame (List.replicate j ()) t tail (List.replicate n ()) depth false []⟩
        ⟨some (.back a),z,frame (List.replicate (j+n) ()) t tail [] depth a
          (bits w (reserve j n))⟩ := by
  induction n generalizing j depth tail v with
  | zero =>
    obtain ⟨k,hk,z,hK⟩ := seed_return (List.replicate j ()) depth t tail v
    rw [ht] at hk hK
    exact ⟨k,hk,false,z,by simpa only [Nat.add_zero,List.replicate_zero,reserve,Finset.range_zero,Finset.prod_empty] using hK⟩
  | succ n ih =>
    let x := baseFactor j^12
    let y := reserve (j+1) n
    let tail' := RecipeReserveReturnStack.frame (bits w x) tail
    have hxy : x*y<2^w := by simpa only [reserve_succ,x,y] using hf
    have hp : 0<x := by unfold x baseFactor;positivity
    have hx := (Nat.le_mul_of_pos_right x (reserve_pos (j+1) n)).trans_lt hxy
    have hy := (Nat.le_mul_of_pos_left y hp).trans_lt hxy
    obtain ⟨p,hp₁,hP⟩ := descend_one t ht (List.replicate n ()) depth tail hx v
    obtain ⟨q,hq,a,z,hQ⟩ := ih (j+1) (()::depth) tail' none hy
    obtain ⟨r,hr,hR⟩ := unwind_one hx hy hxy (List.replicate (j+1+n) ()) t tail depth a z
    have hU := ticks_join hP hQ
    have hV := ticks_join hU hR
    have hsum : j+1+n=j+(n+1) := by omega
    refine ⟨p+q+r,?_,!a,none,?_⟩
    · unfold slicePrice
      omega
    · simpa only [hsum, reserve_succ, x,y,List.replicate_succ] using hV

theorem encoded_reserve {w : ℕ} (t : List Bool) (ht : t.length=w) (j n : ℕ)
    (v : Register) (hf : reserve j n<2^w) :
    ∃ k≤slicePrice w j n+2, ∃ a,
      Ticks (TM2.step machine) k (initial j n t v)
        ⟨none,some a,frame (List.replicate (j+n) ()) t [] [] [] a
          (bits w (reserve j n))⟩ := by
  obtain ⟨k,hk,a,z,hK⟩ := encoded_reserve_slice t ht j n [] [] v hf
  let s := frame (List.replicate (j+n) ()) t [] [] [] a (bits w (reserve j n))
  have step : TM2.step machine ⟨some (.back a),z,s⟩=some ⟨some (.done a),none,s⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with | inl k => rfl | inr k => cases k <;> rfl
  have hEnd : Ticks (TM2.step machine) 2 ⟨some (.back a),z,s⟩ ⟨none,some a,s⟩ :=
    .cons step (ticks_one rfl)
  exact ⟨_,Nat.add_le_add_right hk _,a,ticks_join hK hEnd⟩

def levelMajorant (w L : ℕ) :=
  10*L+(2*L+15)*RecipePowerMachine.localPrice w+40*w^2+110*w+150

theorem level_price_le (w : ℕ) {j L : ℕ} (h : j≤L) :
    RecipeReserveDescentTM2.price j w+3+RecipeReserveUnwindTM2.price w+1≤levelMajorant w L := by
  let q := RecipePowerMachine.localPrice w
  have hh : (2*j+3)*q+12*q=(2*j+15)*q := (Nat.add_mul (2*j+3) 12 q).symm
  have hw := Nat.mul_le_mul_right q (show 2*j+15≤2*L+15 by omega)
  unfold RecipeReserveDescentTM2.price RecipeReserveNodeTM2.price RecipeReserveBaseTM2.price
    RecipeReserveBasePrefixTM2.price RecipeWorkspaceTapeMachine.price CapScaleTM2.price
    RecipeReserveUnwindTM2.price RecipePowerMachine.price levelMajorant
  change 2*(5*j+6)+8+((2*j+3)*q+7*w+5)+7*w+12+26*w+14+(20*w^2+29*w+12)+2+
    13+(12*q+7*w+5)+2+(2*w+3)+1+6*w+10+3+(20*w^2+26*w+12)+1≤
    10*L+(2*L+15)*q+40*w^2+110*w+150
  omega

theorem slice_price_le (w j n L : ℕ) (h : j+n≤L) :
    slicePrice w j n≤7*w+5+n*levelMajorant w L := by
  induction n generalizing j with
  | zero => simp [slicePrice]
  | succ n ih =>
    have a := level_price_le w (show j≤L by omega)
    have b := ih (j+1) (by omega)
    simp only [slicePrice,Nat.succ_mul]
    omega

theorem encoded_reserve_code {w : ℕ} (t : List Bool) (ht : t.length=w)
    (j n L : ℕ) (h : j+n≤L) (hw : 96*L^2+1≤w) (v : Register) :
    ∃ k≤7*w+7+n*levelMajorant w L, ∃ a,
      Ticks (TM2.step machine) k (initial j n t v)
        ⟨none,some a,frame (List.replicate (j+n) ()) t [] [] [] a (bits w (reserveCode j n).val)⟩ := by
  have hfit := (reserveCode_width j n L h).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [reserveCode_val] at hfit
  obtain ⟨k,hk,a,hK⟩ := encoded_reserve t ht j n v hfit
  have hle := slice_price_le w j n L h
  exact ⟨k,by omega,a,by rwa [reserveCode_val]⟩

end Patience.Orders.Query.RecipeReserveTM2
