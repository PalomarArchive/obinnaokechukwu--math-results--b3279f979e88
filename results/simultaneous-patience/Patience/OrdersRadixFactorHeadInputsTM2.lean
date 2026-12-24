module
public import Patience.OrdersRadixFactorHeadCorrect
public import Patience.OrdersDivisionTM2

/-! # Actual tensor radix-head pre-dispatch arithmetic.
Each raw address is consumed into the reversed dividend, divided by
the shared restored suffix divisor, and the quotient physically reversed
twice into the payload factor owner. Both remainders remain in their
original wide banks. -/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadInputsTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := DivisionTM2.Register
inductive Bank | raw (left : Bool) | div (left : Bool) (b : DivisionTM2.Bank) | divisor | work | payload (left : Bool)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase
  | reverseRaw (left : Bool) | putRaw (left bit : Bool)
  | divide (left : Bool) (p : DivisionTM2.Phase)
  | reverseQ (left : Bool) | putQ (left bit : Bool)
  | restoreQ (left : Bool) | putFactor (left bit : Bool)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def slot (l : Bool) : DivisionTM2.Bank → Bank
  | .divisor => .divisor | b => .div l b
def layout (l : Bool) : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨slot l,by intro a b h; cases a <;> cases b <;> simp_all [slot]⟩,fun _ => Equiv.refl Bool⟩
def jump (p : Phase) : Stmt := .goto (fun _ => p)
def pop (b : Bank) (f : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto f)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)
def machine : Phase → Stmt
  | .reverseRaw l => pop (.raw l) (fun | none => .divide l (.initRead,.done) | some x => .putRaw l x)
  | .putRaw l x => push (.div l .dividend) x (.reverseRaw l)
  | .divide l p => relocate (layout l) (Phase.divide l) (fun _ => .reverseQ l) (DivisionTM2.machine p)
  | .reverseQ l => pop (.div l .quotient) (fun | none => .restoreQ l | some x => .putQ l x)
  | .putQ l x => push .work x (.reverseQ l)
  | .restoreQ l => pop .work (fun | none => if l then .reverseRaw false else .done | some x => .putFactor l x)
  | .putFactor l x => push (.payload l) x (.restoreQ l)
  | .done => .halt

def owned (x y d : List Bool) (a b : DivisionMachine.Config) (w l r : List Bool) : Stacks
  | .raw true => x | .raw false => y | .div true k => DivisionTM2.bank a k | .div false k => DivisionTM2.bank b k
  | .divisor => d | .work => w | .payload true => l | .payload false => r
def start (x y d : List Bool) (v : Register) : Cfg :=
  ⟨some (.reverseRaw true),v,owned x y d (DivisionMachine.start [] []) (DivisionMachine.start [] []) [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | divide l p => rw [machine,relocate_calls]; exact DivisionTM2.stack_calls p
  | _ => first | exact le_rfl | exact Nat.zero_le _

/-- Move an actual source word into a distinct destination in reverse order,
with exactly two transitions per symbol and one final empty test. -/
private theorem move {A B : Bank} {P E : Phase} {put : Bool → Phase}
    (hAB : A≠B) (hP : machine P=pop A (fun | none => E | some x => put x))
    (hQ : ∀ x,machine (put x)=push B x P) (s : Stacks) (v : Register) :
    Ticks (TM2.step machine) (2*(s A).length+1) ⟨some P,v,s⟩
      ⟨some E,none,Function.update (Function.update s A []) B ((s A).reverse++s B)⟩ := by
  generalize hx : s A=xs
  induction xs generalizing s v with
  | nil =>
    apply ticks_one
    simp only [TM2.step,hP,pop,TM2.stepAux,hx,List.head?_nil,List.tail_nil,List.reverse_nil,List.nil_append,Option.some.injEq]
    congr 1
    funext j
    by_cases h : j=B
    · subst j; simp [Function.update_of_ne hAB.symm]
    · simp [Function.update_of_ne h]
  | cons x xs ih =>
    let s' := Function.update (Function.update s A xs) B (x::s B)
    have h1 : TM2.step machine ⟨some P,v,s⟩=some ⟨some (put x),some x,Function.update s A xs⟩ := by
      simp only [TM2.step,hP,pop,TM2.stepAux,hx,List.head?_cons,List.tail_cons]
    have h2 : TM2.step machine ⟨some (put x),some x,Function.update s A xs⟩=some ⟨some P,some x,s'⟩ := by
      simp only [TM2.step,hQ,push,jump,TM2.stepAux,s',Function.update_of_ne hAB.symm]
    have he : s' A=xs := by simp [s',Function.update_of_ne hAB]
    have t := ih s' (some x) he
    have h' : Function.update (Function.update s' A []) B (xs.reverse++s' B)=
      Function.update (Function.update s A []) B ((x::xs).reverse++s B) := by
      funext j
      by_cases hc : j=B
      · subst j; simp [s',List.reverse_cons,List.append_assoc]
      · by_cases hd : j=A
        · subst j; simp [Function.update_of_ne hc]
        · simp [s',Function.update_of_ne hc,Function.update_of_ne hd]
    rw [h'] at t
    rw [List.length_cons,show 2*(xs.length+1)+1=2*xs.length+1+1+1 by omega]
    exact .cons h1 (.cons h2 t)

theorem reverse_raw (l : Bool) (s : Stacks) (v : Register) :
    Ticks (TM2.step machine) (2*(s (.raw l)).length+1) ⟨some (.reverseRaw l),v,s⟩
      ⟨some (.divide l (.initRead,.done)),none,
        Function.update (Function.update s (.raw l) []) (.div l .dividend) ((s (.raw l)).reverse++s (.div l .dividend))⟩ :=
  move (by intro e; cases e) rfl (fun _ => rfl) s v

theorem reverse_quotient (l : Bool) (s : Stacks) (v : Register) :
    Ticks (TM2.step machine) (2*(s (.div l .quotient)).length+1) ⟨some (.reverseQ l),v,s⟩
      ⟨some (.restoreQ l),none,
        Function.update (Function.update s (.div l .quotient) []) .work ((s (.div l .quotient)).reverse++s .work)⟩ :=
  move (by intro e; cases e) rfl (fun _ => rfl) s v

theorem restore_quotient (l : Bool) (s : Stacks) (v : Register) :
    Ticks (TM2.step machine) (2*(s .work).length+1) ⟨some (.restoreQ l),v,s⟩
      ⟨some (if l then .reverseRaw false else .done),none,
        Function.update (Function.update s .work []) (.payload l) ((s .work).reverse++s (.payload l))⟩ :=
  move (by intro e; cases e) rfl (fun _ => rfl) s v

private theorem view (l : Bool) (s : Stacks) (k : DivisionTM2.Bank) :
    project (layout l) s k=s (slot l k) := by simp [project,layout]

private theorem framing {l : Bool} {s t : Stacks} {d : DivisionTM2.Bank → List Bool}
    (hp : project (layout l) s=d) (hv : ∀ k,d k=t (slot l k))
    (hf : ∀ j,(∀ k,j≠(layout l).slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=slot l k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

/-- Both actual payload quotients and exact wide tail remainders before
factor evaluation. No factor bit or field result is assumed here. -/
theorem encoded_inputs {w x y d : ℕ} (hx : x<2^w) (hy : y<2^w) (hd : d<2^w) (hd0 : 0<d) (v : Register) :
    let a : DivisionMachine.Config := ⟨.done,[],[],[],bits (w+1) (x%d),[],[],DivisionMachine.cleanInner⟩
    let b : DivisionMachine.Config := ⟨.done,[],[],[],bits (w+1) (y%d),[],[],DivisionMachine.cleanInner⟩
    ∃ k≤44*w^2+96*w+26,
      Ticks (TM2.step machine) k (start (bits w x) (bits w y) (bits (w+1) d) v)
        ⟨some .done,none,owned [] [] (bits (w+1) d) a b [] (bits w (x/d)) (bits w (y/d))⟩ := by
  intro a b
  let X := bits w x
  let Y := bits w y
  let D := bits (w+1) d
  let Q := bits w (x/d)
  let R := bits w (y/d)
  let empty := DivisionMachine.start [] []
  let a0 := DivisionMachine.start X.reverse []
  let b0 := DivisionMachine.start Y.reverse []
  let a1 : DivisionMachine.Config := {a with quotient := Q}
  let b1 : DivisionMachine.Config := {b with quotient := R}
  let s0 := owned X Y D empty empty [] [] []
  let s1 := owned [] Y D a0 empty [] [] []
  let s2 := owned [] Y D a1 empty [] [] []
  let s3 := owned [] Y D a empty Q.reverse [] []
  let s4 := owned [] Y D a empty [] Q []
  let s5 := owned [] [] D a b0 [] Q []
  let s6 := owned [] [] D a b1 [] Q []
  let s7' := owned [] [] D a b R.reverse Q []
  let s8 := owned [] [] D a b [] Q R
  have t0 := reverse_raw true s0 v
  have e0 : Function.update (Function.update s0 (.raw true) []) (.div true .dividend)
      ((s0 (.raw true)).reverse++s0 (.div true .dividend))=s1 := by
    funext k
    cases k with
    | raw l => cases l <;> rfl
    | div l k => cases l <;> cases k <;> first | rfl | (change _ ++ [] = _; rw [List.append_nil]; rfl)
    | payload l => cases l <;> rfl
    | _ => rfl
  rw [e0] at t0
  obtain ⟨k1,h1,z1,t1⟩ := DivisionTM2.encoded_division w x d hx hd hd0 none
  obtain ⟨s,e1,hp1,hf1⟩ := halt_to_next (layout true) (Phase.divide true) (fun _ => Phase.reverseQ true)
    DivisionTM2.machine machine (fun _ => rfl) t1
    (b := ⟨some (.divide true (.initRead,.done)),none,s1⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]; cases j <;> rfl)
  have es1 : s=s2 := by
    apply framing hp1
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf1 j hj]
      cases j with
      | raw l => cases l <;> rfl
      | div l j =>
        cases l <;> cases j <;> first | rfl | exact False.elim (hj .dividend rfl) | exact False.elim (hj .quotient rfl) | exact False.elim (hj .remainder rfl)
      | payload l => cases l <;> rfl
      | _ => rfl
  rw [es1] at e1
  have t2 := reverse_quotient true s2 z1
  have e2 : Function.update (Function.update s2 (.div true .quotient) []) .work
      ((s2 (.div true .quotient)).reverse++s2 .work)=s3 := by
    funext k
    cases k with
    | raw l => cases l <;> rfl
    | div l k => cases l <;> cases k <;> rfl
    | payload l => cases l <;> rfl
    | work => change Q.reverse++[]=Q.reverse; simp
    | _ => rfl
  rw [e2] at t2
  have t3 := restore_quotient true s3 none
  have e3 : Function.update (Function.update s3 .work []) (.payload true)
      ((s3 .work).reverse++s3 (.payload true))=s4 := by
    funext k
    cases k with
    | payload l => cases l <;> simp [s3,s4,owned,Function.update_self,Function.update_of_ne,Q]
    | raw l => cases l <;> rfl
    | div l k => cases l <;> rfl
    | _ => rfl
  rw [e3] at t3
  have t4 := reverse_raw false s4 none
  have e4 : Function.update (Function.update s4 (.raw false) []) (.div false .dividend)
      ((s4 (.raw false)).reverse++s4 (.div false .dividend))=s5 := by
    funext k
    cases k with
    | raw l => cases l <;> rfl
    | div l k => cases l <;> cases k <;> first | rfl | (change _ ++ [] = _; rw [List.append_nil]; rfl)
    | payload l => cases l <;> rfl
    | _ => rfl
  rw [e4] at t4
  obtain ⟨k2,h2,z2,t5⟩ := DivisionTM2.encoded_division w y d hy hd hd0 none
  obtain ⟨s',e5,hp2,hf2⟩ := halt_to_next (layout false) (Phase.divide false) (fun _ => Phase.reverseQ false)
    DivisionTM2.machine machine (fun _ => rfl) t5
    (b := ⟨some (.divide false (.initRead,.done)),none,s5⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view]; cases j <;> rfl)
  have es2 : s'=s6 := by
    apply framing hp2
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf2 j hj]
      cases j with
      | raw l => cases l <;> rfl
      | div l j =>
        cases l <;> cases j <;> first | rfl | exact False.elim (hj .dividend rfl) | exact False.elim (hj .quotient rfl) | exact False.elim (hj .remainder rfl)
      | payload l => cases l <;> rfl
      | _ => rfl
  rw [es2] at e5
  have t6 := reverse_quotient false s6 z2
  have e6 : Function.update (Function.update s6 (.div false .quotient) []) .work
      ((s6 (.div false .quotient)).reverse++s6 .work)=s7' := by
    funext k
    cases k with
    | raw l => cases l <;> rfl
    | div l k => cases l <;> cases k <;> rfl
    | payload l => cases l <;> rfl
    | work => change R.reverse++[]=R.reverse; simp
    | _ => rfl
  rw [e6] at t6
  have t7 := restore_quotient false s7' none
  have e7 : Function.update (Function.update s7' .work []) (.payload false)
      ((s7' .work).reverse++s7' (.payload false))=s8 := by
    funext k
    cases k with
    | payload l => cases l <;> simp [s7',s8,owned,Function.update_self,Function.update_of_ne,R]
    | raw l => cases l <;> rfl
    | div l k => cases l <;> rfl
    | _ => rfl
  rw [e7] at t7
  have h0 : (s0 (.raw true)).length=w := bits_length _ _
  have h2' : (s2 (.div true .quotient)).length=w := bits_length _ _
  have h3 : (s3 .work).length=w := by change Q.reverse.length=w; rw [List.length_reverse]; exact bits_length _ _
  have h4 : (s4 (.raw false)).length=w := bits_length _ _
  have h6 : (s6 (.div false .quotient)).length=w := bits_length _ _
  have h7 : (s7' .work).length=w := by change R.reverse.length=w; rw [List.length_reverse]; exact bits_length _ _
  rw [h0] at t0
  rw [h2'] at t2
  rw [h3] at t3
  rw [h4] at t4
  rw [h6] at t6
  rw [h7] at t7
  refine ⟨2*w+1+k1+(2*w+1)+(2*w+1)+(2*w+1)+k2+(2*w+1)+(2*w+1),by omega,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join t0 e1) t2) t3) t4) e5) t6) t7

noncomputable section
local instance : Fintype DivisionMachine.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RadixFactorHeadInputsTM2
