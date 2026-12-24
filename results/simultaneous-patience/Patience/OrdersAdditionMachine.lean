module
public import Patience.OrdersConditionalMachine
public import Patience.OrdersBinaryMultiply

/-! # Addition by complement and ripple subtraction on bit stacks
This implements the same complement-and-incoming-borrow-one circuit as
Binary.plus. The input has interleaved low-to-high bits, and the output is
low-to-high. Work bits are pushed and then physically moved, one at a time. -/
@[expose] public section
namespace Patience.Orders.Binary.AdditionMachine

open ConditionalMachine (interleave)

inductive Control where
  | read (borrow : Bool)
  | readSecond (borrow x : Bool)
  | pushResult (borrow x complementY : Bool)
  | drain
  | pushOutput (b : Bool)
  | done
  | malformed
deriving DecidableEq, Repr

def controlCode : Control → Fin 7 × Bool × Bool × Bool
  | .read b => (0,b,false,false)
  | .readSecond b x => (1,b,x,false)
  | .pushResult b x y => (2,b,x,y)
  | .drain => (3,false,false,false)
  | .pushOutput b => (4,b,false,false)
  | .done => (5,false,false,false)
  | .malformed => (6,false,false,false)

theorem controlCode_injective : Function.Injective controlCode := by
  intro a b he
  cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  input : List Bool
  acc : List Bool
  output : List Bool
deriving DecidableEq, Repr

/-- Every state change accesses at most one top stack bit or pushes one
bit. The terminal states stutter for the bounded execution relation. -/
def step (c : Config) : Config :=
  match c.pc with
  | .read b =>
    match c.input with
    | [] => {c with pc := .drain}
    | x::xs => {c with pc := .readSecond b x, input := xs}
  | .readSecond b x =>
    match c.input with
    | [] => {c with pc := .malformed}
    | y::ys => {c with pc := .pushResult b x (!y), input := ys}
  | .pushResult b x ny =>
    let z := cell x ny b
    {c with pc := .read z.2, acc := z.1::c.acc}
  | .drain =>
    match c.acc with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .pushOutput b, acc := bs}
  | .pushOutput b => {c with pc := .drain, output := b::c.output}
  | .done | .malformed => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (input : List Bool) : Config := ⟨.read true,input,[],[]⟩

theorem fill (xs ys : List Bool) (h : xs.length=ys.length) (b : Bool) (acc out : List Bool) :
    run (3*xs.length+1) ⟨.read b,interleave xs ys,acc,out⟩ =
      ⟨.drain,[],(Binary.subtract xs (ys.map (!·)) b).1.reverse++acc,out⟩ := by
  induction xs generalizing ys b acc with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
      change run (3*xs.length+1)
        ⟨.read (cell x (!y) b).2,interleave xs ys,(cell x (!y) b).1::acc,out⟩=_
      rw [ih ys h]
      simp [Binary.subtract,List.reverse_cons,List.append_assoc]

theorem drain (bs out : List Bool) :
    run (2*bs.length+1) ⟨.drain,[],bs,out⟩=⟨.done,[],[],bs.reverse++out⟩ := by
  induction bs generalizing out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.drain,[],bs,b::out⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

/-- After two phase changes and five moves per column, the only nonempty
stack is the encoded sum, even when there is an overflow bit. -/
theorem encoded_correct (xs ys : List Bool) (h : xs.length=ys.length) :
    run (5*xs.length+2) (start (interleave xs ys)) =
      ⟨.done,[],[],(Binary.subtract xs (ys.map (!·)) true).1⟩ := by
  let z := Binary.subtract xs (ys.map (!·)) true
  have he : xs.length=(ys.map (!·)).length := by simpa only [List.length_map] using h
  have hz : z.1.length=xs.length := subtract_length xs _ he true
  rw [show 5*xs.length+2=(3*xs.length+1)+(2*xs.length+1) by omega,run_add]
  unfold start
  rw [fill xs ys h]
  change run (2*xs.length+1) ⟨.drain,[],z.1.reverse++[],[]⟩=_
  simp only [List.append_nil]
  simpa only [List.length_reverse,hz,List.reverse_reverse,List.append_nil] using drain z.1.reverse []

/-- The physical machine decodes to the very same source operation on all
width-truncated inputs. Its transition count is not the source's gate count. -/
theorem plus_correct (w x y : ℕ) :
    let r := run (5*w+2) (start (interleave (bits w x) (bits w y)))
    r.pc=.done ∧ r.input=[] ∧ r.acc=[] ∧ value r.output=(plus w x y).1 := by
  intro r
  let xs := bits w x
  let ys := bits w y
  have h : xs.length=ys.length := by simp [xs,ys,bits_length]
  have hx : xs.length=w := bits_length _ _
  have he := encoded_correct xs ys h
  rw [hx] at he
  change r=_ at he
  rw [he]
  unfold plus
  rw [show bits w x=xs from rfl,show bits w y=ys from rfl,invertWires_spec]
  have hn : xs.length=(ys.map (!·)).length := by simpa only [List.length_map] using h
  refine ⟨rfl,rfl,rfl,?_⟩
  change value (Binary.subtract xs (ys.map (!·)) true).1 =
    value (measuredSub xs (ys.map (!·)) true).1.1
  rw [measuredSub_spec _ _ hn true]

/-- On inputs whose sum fits, the machine returns the exact width-w binary
word for the sum in at most 5w+2 transitions from 2w input bits. -/
theorem io_correct (w x y : ℕ) (h : x+y<2^w) :
    let input := interleave (bits w x) (bits w y)
    input.length=2*w ∧ run (5*w+2) (start input)=⟨.done,[],[],bits w (x+y)⟩ := by
  intro input
  let xs := bits w x
  let ys := bits w y
  have hh : xs.length=ys.length := by simp [xs,ys,bits_length]
  have hw : xs.length=w := bits_length _ _
  have hi : input.length=2*w := (ConditionalMachine.interleave_length xs ys hh).trans (congrArg (2*·) hw)
  let z := Binary.subtract xs (ys.map (!·)) true
  have he := encoded_correct xs ys hh
  rw [hw] at he
  change run (5*w+2) (start input)=⟨.done,[],[],z.1⟩ at he
  have hp := (plus_correct w x y).2.2.2
  change value (run (5*w+2) (start input)).output=(plus w x y).1 at hp
  rw [he,plus_spec h] at hp
  have hn : xs.length=(ys.map (!·)).length := by simpa only [List.length_map] using hh
  have hl : z.1.length=(bits w (x+y)).length := by rw [bits_length,←hw]; exact subtract_length xs _ hn true
  have hz := ConditionalMachine.value_word_inj hl (hp.trans (value_bits h).symm)
  exact ⟨hi,by rw [he,hz]⟩

end Patience.Orders.Binary.AdditionMachine
