module
public import Patience.OrdersRecipeWorkspaceTM2
public import Patience.OrdersStackLinker
public import Patience.OrdersRecipeStockWidthPaddingMachine

/-! # Standard stock workspace padding using the original three repeated scans
The same actual source unary loop is relocated separately for copy,
square and scale. Fixed trim and seed tokens are real instructions. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockWidthPaddingTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Tape := List Unit

inductive Bank | one | level | duplicate | square | scale | width | savedL | savedR
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Unit
abbrev Register := RecipeWorkspaceTM2.Register
abbrev Stacks := Bank → Tape

inductive Mode | copy | square | scale
deriving DecidableEq, Repr, Fintype

inductive Phase
  | seed | work (m : Mode) (p : RecipeWorkspaceTM2.Phase)
  | trimCopy (n : Fin 6) | trimSquare (n : Fin 6)
  | seedScale (n : Fin 97) | pad (n : Fin 9) | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def slot : Mode → RecipeWorkspaceTM2.Bank → Bank
  | _,.saveEll => .savedL
  | _,.saveRounds => .savedR
  | .copy,.ell => .level | .copy,.rounds => .one | .copy,.width => .duplicate
  | .square,.ell => .duplicate | .square,.rounds => .level | .square,.width => .square
  | .scale,.ell => .square | .scale,.rounds => .scale | .scale,.width => .width

def layout (m : Mode) : Layout RecipeWorkspaceTM2.Alphabet Alphabet :=
  ⟨⟨slot m,by intro a b h;cases m <;> cases a <;> cases b <;> simp_all [slot]⟩,fun _ => Equiv.refl Unit⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def push (b : Bank) (p : Phase) : Stmt := .push b (fun _ => ()) (jump p)
def pop (b : Bank) (e q : Phase) : Stmt := .pop b (fun _ x => x.map (fun _ => false))
  (.goto (fun | none => e | some _ => q))

def next : Mode → Phase
  | .copy => .trimCopy 5
  | .square => .trimSquare 5
  | .scale => .pad 8

def machine : Phase → Stmt
  | .seed => push .one (.work .copy .outer)
  | .work m q => relocate (layout m) (Phase.work m) (fun _ => next m) (RecipeWorkspaceTM2.machine q)
  | .trimCopy n => if n.val=0 then jump (.work .square .outer) else
      pop .duplicate (.trimCopy n) (.trimCopy ⟨n.val-1,by omega⟩)
  | .trimSquare n => if n.val=0 then jump (.seedScale 96) else
      pop .square (.trimSquare n) (.trimSquare ⟨n.val-1,by omega⟩)
  | .seedScale n => if n.val=0 then jump (.work .scale .outer) else
      push .scale (.seedScale ⟨n.val-1,by omega⟩)
  | .pad n => if n.val=0 then jump .done else push .width (.pad ⟨n.val-1,by omega⟩)
  | .done => .halt

def cfg (p : Phase) (r : Register) (s : Stacks) : Cfg := ⟨some p,r,s⟩

def owned (one level dup square scale width : Tape) : Stacks
  | .one => one
  | .level => level
  | .duplicate => dup
  | .square => square
  | .scale => scale
  | .width => width
  | .savedL | .savedR => []

def start (level : Tape) (r : Register) : Cfg := cfg .seed r (owned [] level [] [] [] [])

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | work m q => rw [machine,relocate_calls]; exact RecipeWorkspaceTM2.stack_calls q
  | trimCopy n | trimSquare n => cases n using Fin.cases <;> decide +revert
  | seedScale n | pad n => cases n using Fin.cases <;> decide +revert
  | _ => first | exact le_rfl | exact Nat.zero_le _

private theorem view (m : Mode) (s : Stacks) (k : RecipeWorkspaceTM2.Bank) :
    project (layout m) s k=s (slot m k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem framed {m : Mode} {s : Stacks} {rd : RecipeWorkspaceTM2.Bank → Tape} {target : Stacks}
    (h : project (layout m) s=rd)
    (hv : ∀ k, rd k=target (slot m k))
    (hf : ∀ j, (∀ k, j≠(layout m).slot k)→s j=target j) : s=target := by
  funext j
  classical
  by_cases hmem : ∃ k, j=slot m k
  · obtain ⟨k,rfl⟩ := hmem
    have hp := congrFun h k
    rw [view] at hp
    exact hp.trans (hv k)
  · exact hf j (fun k e => hmem ⟨k,e⟩)

private theorem seed_step (L : Tape) (r : Register) :
    TM2.step machine (start L r)=some (cfg (.work .copy .outer) r (owned [()] L [] [] [] [])) := by
  simp only [machine,push,jump,start,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
  congr 1
  funext k
  cases k <;> rfl

private theorem trim_c {n : ℕ} (hn : n<6) (L D : Tape) (r : Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (.trimCopy ⟨n,hn⟩) r (owned [()] L (List.replicate n ()++D) [] [] []))
      (cfg (.work .square .outer) (if n=0 then r else some false) (owned [()] L D [] [] [])) := by
  induction n generalizing r with
  | zero => exact ticks_one rfl
  | succ n ih =>
    have h : n<6 := by omega
    have e : TM2.step machine
        (cfg (.trimCopy ⟨n+1,hn⟩) r (owned [()] L (List.replicate (n+1) ()++D) [] [] []))=
        some (cfg (.trimCopy ⟨n,h⟩) (some false) (owned [()] L (List.replicate n ()++D) [] [] [])) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Nat.succ_ne_zero,ite_false,pop,Option.some.injEq,
        Nat.add_sub_cancel]
      congr 1;funext k; cases k <;> rfl
    have hr := ih h (some false)
    have hr' : (if n=0 then some false else some false)=some false := by split <;> rfl
    rw [hr'] at hr
    exact .cons e hr

private theorem trim_s {n : ℕ} (hn : n<6) (L Q : Tape) (r : Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (.trimSquare ⟨n,hn⟩) r (owned [()] L L (List.replicate n ()++Q) [] []))
      (cfg (.seedScale 96) (if n=0 then r else some false) (owned [()] L L Q [] [])) := by
  induction n generalizing r with
  | zero => exact ticks_one rfl
  | succ n ih =>
    have h : n<6 := by omega
    have e : TM2.step machine
        (cfg (.trimSquare ⟨n+1,hn⟩) r (owned [()] L L (List.replicate (n+1) ()++Q) [] []))=
        some (cfg (.trimSquare ⟨n,h⟩) (some false) (owned [()] L L (List.replicate n ()++Q) [] [])) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Nat.succ_ne_zero,ite_false,pop,Option.some.injEq,
        Nat.add_sub_cancel]
      congr 1;funext k; cases k <;> rfl
    have hr := ih h (some false)
    have hr' : (if n=0 then some false else some false)=some false := by split <;> rfl
    rw [hr'] at hr
    exact .cons e hr

private theorem seed_scale {n : ℕ} (hn : n<97) (L sq s : Tape) (r : Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (.seedScale ⟨n,hn⟩) r (owned [()] L L sq s []))
      (cfg (.work .scale .outer) r (owned [()] L L sq (List.replicate n ()++s) [])) := by
  induction n generalizing s with
  | zero => exact ticks_one rfl
  | succ n ih =>
    have h : n<97 := by omega
    have e : TM2.step machine (cfg (.seedScale ⟨n+1,hn⟩) r (owned [()] L L sq s []))=
        some (cfg (.seedScale ⟨n,h⟩) r (owned [()] L L sq (()::s) [])) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Nat.succ_ne_zero,ite_false,push,jump,
        Option.some.injEq,Nat.add_sub_cancel]
      congr 1;funext k;cases k <;> rfl
    have hr := ih h (()::s)
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .cons e hr

private theorem pad_width {n : ℕ} (hn : n<9) (L sq s w : Tape) (r : Register) :
    Ticks (TM2.step machine) (n+1)
      (cfg (.pad ⟨n,hn⟩) r (owned [()] L L sq s w))
      (cfg .done r (owned [()] L L sq s (List.replicate n ()++w))) := by
  induction n generalizing w with
  | zero => exact ticks_one rfl
  | succ n ih =>
    have h : n<9 := by omega
    have e : TM2.step machine (cfg (.pad ⟨n+1,hn⟩) r (owned [()] L L sq s w))=
        some (cfg (.pad ⟨n,h⟩) r (owned [()] L L sq s (()::w))) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Nat.succ_ne_zero,ite_false,push,jump,
        Option.some.injEq,Nat.add_sub_cancel]
      congr 1;funext k;cases k <;> rfl
    have hr := ih h (()::w)
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .cons e hr

private theorem run_work (m : Mode) (L R : ℕ) (r : Register) (s t : Stacks)
    (h0 : ∀ k, s (slot m k)=RecipeWorkspaceTM2.bank
      (RecipeWorkspaceTapeMachine.start (List.replicate L ()) (List.replicate R ())) k)
    (h1 : ∀ k, t (slot m k)=RecipeWorkspaceTM2.bank
      ⟨.done,List.replicate L (),List.replicate R (),[],[],List.replicate (L*R+5) ()⟩ k)
    (hf : ∀ j, (∀ k, j≠slot m k)→s j=t j) :
    ∃ k≤RecipeWorkspaceTapeMachine.price L R+1, ∃ v,
      Ticks (TM2.step machine) k (cfg (.work m .outer) r s) (cfg (next m) v t) := by
  obtain ⟨k,hk,v,hK⟩ := RecipeWorkspaceTM2.encoded_width L R r
  have hr : Related (layout m) (Phase.work m) (fun _ => next m)
      (RecipeWorkspaceTM2.active (RecipeWorkspaceTapeMachine.start (List.replicate L ()) (List.replicate R ())) r)
      (cfg (.work m .outer) r s) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [view]
    exact h0 k
  obtain ⟨u,hu,hp,hf'⟩ := halt_to_next (layout m) (Phase.work m) (fun _ => next m)
    RecipeWorkspaceTM2.machine machine (fun _ => rfl) hK hr
  have he : u=t := framed hp (fun k => (h1 k).symm) (fun j hj => (hf' j hj).trans (hf j hj))
  rw [he] at hu
  exact ⟨k,hk,v,hu⟩

theorem encoded_padding (L : ℕ) (r : Register) :
    let l := List.replicate L ()
    let sq := List.replicate (L^2) ()
    let sc := List.replicate 96 ()
    let w := List.replicate (96*L^2+13) ()
    ∃ k≤RecipeStockWidthPaddingMachine.price L+1, ∃ v,
      Ticks (TM2.step machine) k (start l r) ⟨none,v,owned [()] l l sq sc w⟩ := by
  intro l sq sc w
  let l5 := List.replicate (L+5) ()
  let s5 := List.replicate (L^2+5) ()
  let w5 := List.replicate (96*L^2+5) ()
  obtain ⟨i,hi,v,hi'⟩ := run_work .copy L 1 r (owned [()] l [] [] [] []) (owned [()] l l5 [] [] [])
    (by intro k;cases k <;> rfl)
    (by intro k;cases k <;> simp [slot,owned,RecipeWorkspaceTM2.bank,l,l5])
    (by intro j h;cases j <;> first | rfl | exact False.elim (h .width rfl))
  have t0 := ticks_join (ticks_one (seed_step l r)) hi'
  have hcopy : List.replicate 5 ()++l=l5 := by
    rw [←List.replicate_add,Nat.add_comm]
  have hc := trim_c (n := 5) (by decide) l l v
  rw [hcopy] at hc
  obtain ⟨j,hj,v',hj'⟩ := run_work .square L L (some false) (owned [()] l l [] [] [])
    (owned [()] l l s5 [] []) (by intro k;cases k <;> rfl)
    (by intro k;cases k <;> simp [slot,owned,RecipeWorkspaceTM2.bank,l,s5,pow_two])
    (by intro j h;cases j <;> first | rfl | exact False.elim (h .width rfl))
  have hsq : List.replicate 5 ()++sq=s5 := by
    rw [←List.replicate_add,Nat.add_comm]
  have hs := trim_s (n := 5) (by decide) l sq v'
  rw [hsq] at hs
  have he := seed_scale (n := 96) (by decide) l sq [] (some false)
  rw [List.append_nil] at he
  obtain ⟨k,hk,v'',hk'⟩ := run_work .scale (L^2) 96 (some false) (owned [()] l l sq sc [])
    (owned [()] l l sq sc w5) (by intro k;cases k <;> rfl)
    (by intro k;cases k <;> simp [slot,owned,RecipeWorkspaceTM2.bank,sq,sc,w5,Nat.mul_comm])
    (by intro j h;cases j <;> first | rfl | exact False.elim (h .width rfl))
  have hw : List.replicate 8 ()++w5=w := by
    rw [←List.replicate_add,show 8+(96*L^2+5)=96*L^2+13 by omega]
  have hp := pad_width (n := 8) (by decide) l sq sc w5 v''
  rw [hw] at hp
  have stop : Ticks (TM2.step machine) 1 (cfg .done v'' (owned [()] l l sq sc w))
      ⟨none,v'',owned [()] l l sq sc w⟩ := ticks_one rfl
  have t1 := ticks_join t0 hc
  have t2 := ticks_join t1 hj'
  have t3 := ticks_join t2 hs
  have t4 := ticks_join t3 he
  have t5 := ticks_join t4 hk'
  have t6 := ticks_join t5 hp
  refine ⟨_,?_,v'',ticks_join t6 stop⟩
  unfold RecipeStockWidthPaddingMachine.price
  omega

end Patience.Orders.Query.RecipeStockWidthPaddingTM2
