module
public import Patience.OrdersRecipeBinaryToUnaryTM2
public import Patience.OrdersRecipeStockWidthPaddingTM2
public import Patience.OrdersStockWidthFrameTM2
public import Patience.OrdersRecipeBinaryStockChooser

/-! # Actual standard source input frame for the original stock chooser
Decoded level, physical padding, and widened cap/template are transferred
in place between the three real finite stack programs. -/
@[expose] public section
namespace Patience.Orders.Query.StockInputFrameTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank
  | decode (b : RecipeBinaryToUnaryTM2.Bank)
  | padding (b : RecipeStockWidthPaddingTM2.Bank)
  | frame (b : StockWidthFrameTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .decode b => RecipeBinaryToUnaryTM2.Alphabet b
  | .padding b => RecipeStockWidthPaddingTM2.Alphabet b
  | .frame b => StockWidthFrameTM2.Alphabet b

abbrev Register := RecipeBinaryToUnaryTM2.Register

inductive Phase
  | decode (p : RecipeBinaryToUnaryTM2.Phase)
  | pad (a : Bool) (p : RecipeStockWidthPaddingTM2.Phase)
  | frame (a : Bool) (p : StockWidthFrameTM2.Phase)
  | done (a : Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def levelBank (a : Bool) : RecipeBinaryToUnaryTM2.Bank := if a then .a1 else .a0

def padSlot (a : Bool) : RecipeStockWidthPaddingTM2.Bank → Bank
  | .level => .decode (levelBank a)
  | k => .padding k

def frameSlot : StockWidthFrameTM2.Bank → Bank
  | .pad => .padding .width
  | k => .frame k

def decodeLayout : Layout RecipeBinaryToUnaryTM2.Alphabet Alphabet :=
  ⟨⟨Bank.decode,fun _ _ h => Bank.decode.inj h⟩,fun _ => Equiv.refl _⟩

def padLayout (a : Bool) : Layout RecipeStockWidthPaddingTM2.Alphabet Alphabet :=
  ⟨⟨padSlot a,by intro x y h;cases a <;> cases x <;> cases y <;> simp_all [padSlot,levelBank]⟩,
    fun k => match k with
      | .level => by cases a <;> exact Equiv.refl Unit
      | .one | .duplicate | .square | .scale | .width | .savedL | .savedR => Equiv.refl Unit⟩

def frameLayout : Layout StockWidthFrameTM2.Alphabet Alphabet :=
  ⟨⟨frameSlot,by intro x y h;cases x <;> cases y <;> simp_all [frameSlot]⟩,
    fun k => match k with
      | .pad => Equiv.refl Unit
      | .src | .rev | .template | .out => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .decode p => relocate decodeLayout Phase.decode (fun s => .pad (s.getD false) .seed)
      (RecipeBinaryToUnaryTM2.machine p)
  | .pad a p => relocate (padLayout a) (Phase.pad a) (fun _ => .frame a .read)
      (RecipeStockWidthPaddingTM2.machine p)
  | .frame a p => relocate frameLayout (Phase.frame a) (fun _ => .done a)
      (StockWidthFrameTM2.machine p)
  | .done a => .load (fun _ => some a) .halt

def owned (d : RecipeBinaryToUnaryTM2.Stacks) (p : RecipeStockWidthPaddingTM2.Stacks)
    (f : ∀ b,List (StockWidthFrameTM2.Alphabet b)) : Stacks
  | .decode b => d b
  | .padding b => p b
  | .frame b => f b

def initial (lv cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.decode (.wire .read)),v,owned (RecipeBinaryToUnaryTM2.owned false lv []) (fun _ => [])
    (StockWidthFrameTM2.bank (RecipeStockWidthFrameMachine.start cap []))⟩

def widthBudget (L : ℕ) := 96*L^2+13

def price (w L ell : ℕ) := RecipeBinaryToUnaryMachine.price w L+2+
  RecipeStockWidthPaddingMachine.price L+1+5*(ell+widthBudget L)+4+1

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | decode p => rw [machine,relocate_calls];exact RecipeBinaryToUnaryTM2.stack_calls p
  | pad a p => rw [machine,relocate_calls];exact RecipeStockWidthPaddingTM2.stack_calls p
  | frame a p => rw [machine,relocate_calls];exact StockWidthFrameTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem decodeView (s : Stacks) (k : RecipeBinaryToUnaryTM2.Bank) :
    project decodeLayout s k=s (.decode k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def levelOut (s : Stacks) (a : Bool) : List Unit :=
  if a then s (.decode .a1) else s (.decode .a0)

private theorem padLevel (s : Stacks) (a : Bool) :
    project (padLayout a) s .level=levelOut s a := by
  cases a <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem padOther (s : Stacks) (a : Bool) (k : RecipeStockWidthPaddingTM2.Bank)
    (h : k≠.level) : project (padLayout a) s k=s (.padding k) := by
  cases k <;> first | exact False.elim (h rfl) | (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem frame_src (s : Stacks) :
    project frameLayout s StockWidthFrameTM2.Bank.src=s (frameSlot StockWidthFrameTM2.Bank.src) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem frame_pad (s : Stacks) :
    project frameLayout s StockWidthFrameTM2.Bank.pad=s (frameSlot StockWidthFrameTM2.Bank.pad) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem frame_rev (s : Stacks) :
    project frameLayout s StockWidthFrameTM2.Bank.rev=s (frameSlot StockWidthFrameTM2.Bank.rev) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem frame_template (s : Stacks) :
    project frameLayout s StockWidthFrameTM2.Bank.template=s (frameSlot StockWidthFrameTM2.Bank.template) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem frame_out (s : Stacks) :
    project frameLayout s StockWidthFrameTM2.Bank.out=s (frameSlot StockWidthFrameTM2.Bank.out) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem encoded_frame {w L : ℕ} (hL : L<2^w) (R : ℕ) (r : Register) :
    let ell := inputLength R
    let wide := W L R
    ∃ k≤price w L ell, ∃ a, ∃ s' : Stacks,
      Ticks (TM2.step machine) k (initial (bits w L) (bits ell R) r) ⟨none,some a,s'⟩ ∧
      levelOut s' a=List.replicate L () ∧ s' (.frame .template)=List.replicate wide false ∧
      s' (.frame .out)=bits wide R := by
  intro ell wide
  let lv := bits w L
  let cap := bits ell R
  let u := List.replicate L ()
  let sq := List.replicate (L^2) ()
  let sc := List.replicate 96 ()
  let p := widthBudget L
  let pd := List.replicate p ()
  obtain ⟨i,hi,a,hI⟩ := RecipeBinaryToUnaryTM2.encoded_binary_to_unary hL r
  have h0 : Related decodeLayout Phase.decode (fun s => .pad (s.getD false) .seed)
      (RecipeBinaryToUnaryTM2.initial lv r) (initial lv cap r) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [decodeView]
    rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next decodeLayout Phase.decode (fun s => .pad (s.getD false) .seed)
    RecipeBinaryToUnaryTM2.machine machine (fun _ => rfl) hI h0
  let c : Cfg := ⟨some (.pad a .seed),some a,s⟩
  have h1 : Related (padLayout a) (Phase.pad a) (fun _ => .frame a .read)
      (RecipeStockWidthPaddingTM2.start u (some a)) c := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | level =>
      rw [padLevel]
      cases a with
      | false =>
        have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a0
        rw [decodeView] at e
        exact e
      | true =>
        have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a1
        rw [decodeView] at e
        exact e
    | _ =>
      rw [padOther _ _ _ (by decide)]
      apply hF
      intro q e
      cases e
  obtain ⟨j,hj,v,hJ⟩ := RecipeStockWidthPaddingTM2.encoded_padding L (some a)
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next (padLayout a) (Phase.pad a) (fun _ => .frame a .read)
    RecipeStockWidthPaddingTM2.machine machine (fun _ => rfl) hJ h1
  let c1 : Cfg := ⟨some (.frame a .read),v,t⟩
  have last_pad : t (.padding .width)=pd := by
    have e := congrFun hQ RecipeStockWidthPaddingTM2.Bank.width
    rw [padOther _ _ _ (by decide)] at e
    exact e
  have fBank (k : StockWidthFrameTM2.Bank) :
      t (.frame k)=(initial lv cap r).stk (.frame k) :=
    (hG (.frame k) (by intro j e; cases j <;> cases a <;> cases e)).trans
      (hF (.frame k) (by intro j e; cases e))
  have h2 : Related frameLayout (Phase.frame a) (fun _ => .done a)
      (StockWidthFrameTM2.active (RecipeStockWidthFrameMachine.start cap pd) v) c1 := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | pad => rw [frame_pad]; exact last_pad
    | src => rw [frame_src]; exact fBank _
    | rev => rw [frame_rev]; exact fBank _
    | template => rw [frame_template]; exact fBank _
    | out => rw [frame_out]; exact fBank _
  obtain ⟨k,hk,v',hK⟩ := StockWidthFrameTM2.encoded_frame cap p v
  obtain ⟨f,hU,hE,hO⟩ := halt_to_next frameLayout (Phase.frame a) (fun _ => .done a)
    StockWidthFrameTM2.machine machine (fun _ => rfl) hK h2
  have hlevel : levelOut f a=u := by
    have e := congrFun hQ RecipeStockWidthPaddingTM2.Bank.level
    rw [padLevel] at e
    cases a with
    | false =>
      exact (hO (.decode .a0) (by intro j;cases j <;> decide)).trans e
    | true =>
      exact (hO (.decode .a1) (by intro j;cases j <;> decide)).trans e
  have hTemp := congrFun hE StockWidthFrameTM2.Bank.template
  have hCap := congrFun hE StockWidthFrameTM2.Bank.out
  rw [frame_template] at hTemp
  rw [frame_out] at hCap
  have hw : ell+p=wide := by unfold p widthBudget wide W ell;omega
  have hR : R<2^ell := Nat.lt_pow_succ_log_self (by decide : 1<2) R
  have outTemp : f (.frame .template)=List.replicate wide false := by
    change f (.frame .template)=List.replicate (cap.length+p) false at hTemp
    rw [show cap.length=ell from bits_length _ _,hw] at hTemp
    exact hTemp
  have outCap : f (.frame .out)=bits wide R := by
    change f (.frame .out)=cap++List.replicate p false at hCap
    rw [←hw,←SpanPacketMachine.high_zeros hR]
    exact hCap
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done a),v',f⟩ ⟨none,some a,f⟩ := ticks_one rfl
  have hX := ticks_join hS hT
  have hY := ticks_join hX hU
  refine ⟨i+j+k+1,?_,a,f,ticks_join hY stop,hlevel,outTemp,outCap⟩
  change k≤5*(cap.length+p)+4 at hk
  rw [show cap.length=ell from bits_length _ _] at hk
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hi hj) hk) 1

end Patience.Orders.Query.StockInputFrameTM2
