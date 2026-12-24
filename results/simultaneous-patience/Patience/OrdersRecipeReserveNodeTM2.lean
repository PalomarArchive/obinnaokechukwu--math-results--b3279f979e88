module
public import Patience.OrdersRecipeReserveBaseTM2
public import Patience.OrdersRecipeReserveReturnTM2
public import Patience.OrdersRecipeReserveNodeOwner

/-! # Real standard descent node and actual ternary pending frame
The generated baseFactor is already in the source bank. Twelve literal
physical unary pushes initialize the second power. The selected output
owner of that power is consumed directly by continuation serialization. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveNodeTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := RecipeReserveBaseTM2.Bank
abbrev Pow := RecipePowerTM2.Bank
abbrev Bank := Prev ⊕ (Pow ⊕ Unit)

set_option synthInstance.maxSize 4096 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Prev ⊕ (Pow ⊕ Unit)))
abbrev Alphabet : Bank → Type
  | .inl k => RecipeReserveBaseTM2.Alphabet k
  | .inr (.inl k) => RecipePowerTM2.Alphabet k
  | .inr (.inr _) => Option Bool
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
abbrev Register := RecipePowerTM2.Register

inductive Phase
  | prev (q : RecipeReserveBaseTM2.Phase)
  | seed (a : Bool) (n : Fin 13)
  | pow (a : Bool) (q : RecipePowerTM2.Phase)
  | pack (a b : Bool) (q : RecipeReserveReturnStack.Phase)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev expKey : Bank := .inr (.inl (.inl .exp))
def baseKey : Prev := .inr (.inr .out)
abbrev stackKey : Bank := .inr (.inr ())
def valKey (b : Bool) : Bank :=
  if b then .inr (.inl (.inl .a1)) else .inr (.inl (.inl .a0))

def prevLayout : Layout RecipeReserveBaseTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def home (k : Pow) : Σ j : Bank, RecipePowerTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .base => ⟨.inl baseKey,Equiv.refl Bool⟩
  | k => ⟨.inr (.inl k),Equiv.refl _⟩

def slot (k : Pow) : Bank := (home k).1

theorem slots_injective : Injective slot := by
  rintro (x|x) (y|y) h <;> cases x <;> cases y <;> simp_all [slot,home]

def powLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def packSlot (b : Bool) : RecipeReserveReturnTM2.Bank → Bank
  | .word => valKey b
  | .stack => stackKey

def packLayout (b : Bool) : Layout RecipeReserveReturnTM2.Alphabet Alphabet :=
  ⟨⟨packSlot b,by intro k l h; cases b <;> cases k <;> cases l <;> simp_all [packSlot,valKey,stackKey]⟩,
    fun k => match k with
      | .word => by cases b <;> exact Equiv.refl Bool
      | .stack => Equiv.refl (Option Bool)⟩

def machine : Phase → Stmt
  | .prev q => relocate prevLayout Phase.prev (fun r => .seed (r.getD false) 12)
      (RecipeReserveBaseTM2.machine q)
  | .seed a n => if h : n.val=0 then .goto (fun _ => .pow a (.lit (.take (.literal 1))))
      else .push expKey (fun _ => ()) (.goto (fun _ => .seed a ⟨n.val-1,by omega⟩))
  | .pow a q => relocate powLayout (Phase.pow a) (fun r => .pack a (r.getD false) .mark)
      (RecipePowerTM2.machine q)
  | .pack a b q => relocate (packLayout b) (Phase.pack a b) (fun _ => .done a)
      (RecipeReserveReturnTM2.machine q)
  | .done a => .load (fun _ => some a) .halt

def initial (u : List Unit) (t : List Bool) (tail : List (Option Bool)) (v : Register) : Cfg :=
  ⟨some (.prev (.pref (.seed false))),v,fun
    | .inl k => (RecipeReserveBaseTM2.initial u t v).stk k
    | .inr (.inl _) => []
    | .inr (.inr _) => tail⟩

def terminal (f : RecipeReserveBaseTM2.Stacks) (tail : List (Option Bool)) : Stacks
  | .inl k => f k
  | .inr (.inl _) => []
  | .inr (.inr _) => tail

def price (j w : ℕ) := RecipeReserveBaseTM2.price j w+13+
  RecipePowerMachine.price w 12+2+(2*w+3)+1

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | prev q => rw [machine,relocate_calls];exact RecipeReserveBaseTM2.stack_calls q
  | seed a n =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  | pow a q => rw [machine,relocate_calls]; exact RecipePowerTM2.stack_calls q
  | pack a b q => rw [machine,relocate_calls]; exact RecipeReserveReturnTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem prevView (s : Stacks) (k : Prev) : project prevLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem power_word (s : Stacks) (b : Bool) :
    project (packLayout b) s RecipeReserveReturnTM2.Bank.word=
      if b then s (.inr (.inl (.inl .a1))) else s (.inr (.inl (.inl .a0))) := by
  cases b <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem power_stack (s : Stacks) :
    project (packLayout b) s RecipeReserveReturnTM2.Bank.stack=s stackKey := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem seed (n : ℕ) (hn : n<13) (s : Stacks) (a : Bool) (r : Register) :
    Ticks (TM2.step machine) (n+1) ⟨some (.seed a ⟨n,hn⟩),r,s⟩
      ⟨some (.pow a (.lit (.take (.literal 1)))),r,
        update s expKey (List.replicate n ()++s expKey)⟩ := by
  induction n generalizing s with
  | zero =>
    have hU : update s expKey ([]++s expKey)=s := by exact Function.update_eq_self _ _
    rw [List.replicate_zero,hU]
    exact ticks_one rfl
  | succ n ih =>
    let f := update s expKey (()::s expKey)
    have hS : TM2.step machine ⟨some (.seed a ⟨n+1,hn⟩),r,s⟩=
        some (⟨some (.seed a ⟨n,by omega⟩),r,f⟩ : Cfg) := by
      rfl
    have hT := ih (by omega) f
    have hE : update f expKey (List.replicate n ()++f expKey)=
        update s expKey (List.replicate (n+1) ()++s expKey) := by
      have hF : f expKey=()::s expKey := Function.update_self _ _ _
      rw [hF]
      simp only [f,Function.update_idem]
      congr 1
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hE] at hT
    exact .cons hS hT

theorem encoded_push {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (tail : List (Option Bool)) (hf : baseFactor j^12<2^w) (v : Register) :
    let p := 3^(2*j+3)
    ∃ n≤price j w, ∃ a, Ticks (TM2.step machine) n (initial (List.replicate j ()) t tail v)
      ⟨none,some a,terminal
        (RecipeReserveBaseTM2.finished (List.replicate j ()) t (bits w 3) (bits w p) (bits w 1)
          (bits w (p+1)) (bits w 4) (bits w (baseFactor j)) a)
        (RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail)⟩ := by
  intro p
  let u := List.replicate j ()
  let base := bits w (baseFactor j)
  let leaf := bits w (baseFactor j^12)
  let full := RecipeReserveReturnStack.frame leaf tail
  let e := List.replicate 12 ()
  have hp : 0<baseFactor j := by unfold baseFactor; positivity
  have hB : baseFactor j<2^w := (Nat.le_self_pow (by decide : 12≠0) _).trans_lt hf
  obtain ⟨i,hi,a,hI⟩ := RecipeReserveBaseTM2.encoded_base t ht hB v
  let f := RecipeReserveBaseTM2.finished u t (bits w 3) (bits w p) (bits w 1)
    (bits w (p+1)) (bits w 4) base a
  have h0 : Related prevLayout Phase.prev (fun r => .seed (r.getD false) 12)
      (RecipeReserveBaseTM2.initial u t v) (initial u t tail v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [prevView];rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next prevLayout Phase.prev (fun r => .seed (r.getD false) 12)
    RecipeReserveBaseTM2.machine machine (fun _ => rfl) hI h0
  have hs (k : Prev) : s (.inl k)=f k := by
    have z := congrFun hP k
    rwa [prevView] at z
  have empty (k : Pow) : s (.inr (.inl k))=[] := hF _ (by intro z eq;cases eq)
  have old : s stackKey=tail := hF _ (by intro z eq;cases eq)
  have hE : s expKey=[] := empty _
  have hSeed := seed 12 (by decide) s a (some a)
  rw [hE,List.append_nil] at hSeed
  let q := update s expKey e
  have fresh (k : Pow) (h : k≠.inl .exp) : q (.inr (.inl k))=[] := by
    change update s expKey e (.inr (.inl k))=[]
    rw [Function.update_of_ne (by intro en; exact h (Sum.inl_injective (Sum.inr_injective en)))]
    exact empty k
  obtain ⟨j₁,hj,hJ⟩ := RecipePowerTM2.encoded_source_power hB hp hf (some a)
  let side : Bool := false
  have h1 : Related powLayout (Phase.pow a) (fun r => .pack a (r.getD false) .mark)
      (RecipePowerTM2.initial e base (some a))
      (⟨some (.pow a (.lit (.take (.literal 1)))),some a,q⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k =>
      cases k with
      | exp =>
        change List.map id (q expKey)=e; rw [List.map_id_fun];exact Function.update_self expKey e s
      | base =>
        change List.map id (q (.inl baseKey))=base
        change List.map id (update s expKey e (.inl baseKey))=base
        rw [List.map_id_fun,Function.update_of_ne (by decide : Sum.inl baseKey≠expKey)]
        exact hs _
      | _ => change List.map id (q _) = []; rw [List.map_id_fun]; exact fresh _ (by decide +revert)
    | inr k => cases k <;> (change List.map id (q _) = []; rw [List.map_id_fun]; exact fresh _ (by decide))
  obtain ⟨m,hM,hQ,hG⟩ := halt_to_next powLayout (Phase.pow a) (fun r => .pack a (r.getD false) .mark)
    RecipePowerTM2.machine machine (fun _ => rfl) hJ h1
  have hTail : m stackKey=tail :=
    (hG _ (by rintro (k|k) <;> cases k <;> intro eq <;> cases eq)).trans
      ((Function.update_of_ne (by decide : stackKey≠expKey) e s).trans old)
  have hLeaf : m (.inr (.inl (.inl .a0)))=leaf := by
    have z := congrFun hQ (Sum.inl RecipePowerLoopTM2.Bank.a0)
    change List.map id (m (.inr (.inl (.inl .a0))))=leaf at z
    rwa [List.map_id_fun] at z
  obtain ⟨l,hl,v',hL⟩ := RecipeReserveReturnTM2.encoded_push leaf tail (some side)
  have h2 : Related (packLayout side) (Phase.pack a side) (fun _ => .done a)
      (RecipeReserveReturnTM2.active ⟨.mark,leaf,tail⟩ (some side))
      (⟨some (.pack a side .mark),some side,m⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | word => rw [power_word]; exact hLeaf
    | stack => rw [power_stack];exact hTail
  obtain ⟨z,hZ,hU,hW⟩ := halt_to_next (packLayout side) (Phase.pack a side) (fun _ => .done a)
    RecipeReserveReturnTM2.machine machine (fun _ => rfl) hL h2
  have hDone : z=terminal f full := by
    funext k
    cases k with
    | inl k =>
      rw [hW _ (by intro j;cases side <;> cases j <;> intro eq <;> cases eq)]
      by_cases eq : k=baseKey
      · subst k
        have en := congrFun hQ (Sum.inl RecipePowerLoopTM2.Bank.base)
        change List.map id (m (.inl baseKey))=base at en
        rw [List.map_id_fun] at en
        exact en
      · have ne : ∀ k', Sum.inl k≠slot k' := by
          rintro (k'|k') <;> cases k' <;> intro en <;>
            first | exact eq (Sum.inl_injective en) | cases en
        have hNe : (Sum.inl k : Bank)≠expKey := by intro e';cases e'
        exact (hG _ ne).trans ((Function.update_of_ne hNe e s).trans (hs _))
    | inr k =>
      cases k with
      | inr k =>
        cases k
        have en := congrFun hU RecipeReserveReturnTM2.Bank.stack
        rw [power_stack] at en
        exact en
      | inl k =>
        by_cases eh : (.inr (.inl k) : Bank)=valKey side
        · have en := congrFun hU RecipeReserveReturnTM2.Bank.word
          rw [power_word] at en
          change z (Sum.inr (Sum.inl (Sum.inl .a0)))=[] at en
          change (Sum.inr (Sum.inl k) : Bank)=.inr (.inl (.inl .a0)) at eh
          rw [eh]
          exact en
        · rw [hW _ (by intro j;cases j with | word => exact eh | stack => intro eq; cases eq)]
          have en := congrFun hQ k
          cases k with
          | inl k =>
            cases k with
            | base =>
              have ne : ∀ k, (Sum.inr (Sum.inl (Sum.inl .base)) : Bank)≠slot k := by
                rintro (k|k) <;> cases k <;> intro eq <;> cases eq
              exact (hG _ ne).trans (fresh (.inl .base) (by decide))
            | a0 => exact False.elim (eh rfl)
            | a1 => change List.map id _=_ at en; rw [List.map_id_fun] at en; exact en
            | _ => change List.map id _=_ at en; rw [List.map_id_fun] at en;exact en
          | inr k => cases k <;> (change List.map id _=_ at en; rw [List.map_id_fun] at en;exact en)
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done a),v',z⟩ ⟨none,some a,z⟩ := ticks_one rfl
  have hA := ticks_join hS hSeed
  have hB' := ticks_join hA hM
  have hC := ticks_join hB' hZ
  rw [hDone] at hC stop
  refine ⟨_,?_,a,ticks_join hC stop⟩
  rw [show leaf.length=w from bits_length _ _] at hl
  unfold price
  omega

end Patience.Orders.Query.RecipeReserveNodeTM2
