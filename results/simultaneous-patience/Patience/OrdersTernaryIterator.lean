module
public import Patience.OrdersFieldWords

/-! # Physical carry iteration on a ternary coefficient stack

A symbol is one element of the fixed alphabet ZMod 3. The low coefficient
is at the top. Reading a digit consumes it; the result is pushed onto
one reverse work stack and physically restored to the original stack.
The width is detected by stack exhaustion, never by an integer register. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryIterator

def digit (b : Bool) (x : K) : K × Bool :=
  if b then if x=2 then (0,true) else (x+1,false) else (x,false)

def carry : Bool → List K → List K × Bool
  | b,[] => ([],b)
  | b,x::xs =>
    let d := digit b x
    let z := carry d.2 xs
    (d.1::z.1,z.2)

theorem carry_false (xs : List K) : carry false xs=(xs,false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [carry,digit,ih]

theorem carry_length (b : Bool) (xs : List K) : (carry b xs).1.length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [carry,ih]

inductive Control where
  | read (pending : Bool)
  | put (pending : Bool) (x : K)
  | restore (overflow : Bool)
  | replace (overflow : Bool) (x : K)
  | ready (overflow : Bool)
deriving DecidableEq, Repr

def controlCode : Control → Fin 5 × Bool × K
  | .read b => (0,b,0)
  | .put b x => (1,b,x)
  | .restore b => (2,b,0)
  | .replace b x => (3,b,x)
  | .ready b => (4,b,0)

theorem controlCode_injective : Function.Injective controlCode := by
  intro a b he
  cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  word : List K
  work : List K
deriving DecidableEq, Repr

/-- A move reads/pops or pushes at most one symbol. Success can restart
in one further control transition; overflow is terminal. -/
def step (c : Config) : Config :=
  match c.pc with
  | .read b =>
    match c.word with
    | [] => {c with pc := .restore b}
    | x::xs =>
      let d := digit b x
      {c with pc := .put d.2 d.1, word := xs}
  | .put b x => {c with pc := .read b, work := x::c.work}
  | .restore b =>
    match c.work with
    | [] => {c with pc := .ready b}
    | x::xs => {c with pc := .replace b x, work := xs}
  | .replace b x => {c with pc := .restore b, word := x::c.word}
  | .ready false => {c with pc := .read true}
  | .ready true => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (word : List K) : Config := ⟨.read true,word,[]⟩

theorem fill (xs work : List K) (b : Bool) :
    run (2*xs.length+1) ⟨.read b,xs,work⟩ =
      let z := carry b xs
      ⟨.restore z.2,[],z.1.reverse++work⟩ := by
  induction xs generalizing b work with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.read (digit b x).2,xs,(digit b x).1::work⟩=_
    rw [ih]
    simp [carry,List.reverse_cons,List.append_assoc]

theorem drain (xs word : List K) (b : Bool) :
    run (2*xs.length+1) ⟨.restore b,word,xs⟩=⟨.ready b,xs.reverse++word,[]⟩ := by
  induction xs generalizing word with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.restore b,x::word,xs⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

/-- Exactly two scanning passes over the word, with no scratch left. -/
theorem word_run (xs : List K) :
    run (4*xs.length+2) (start xs) =
      let z := carry true xs
      ⟨.ready z.2,z.1,[]⟩ := by
  let z := carry true xs
  have hlen : z.1.length=xs.length := carry_length true xs
  rw [show 4*xs.length+2=(2*xs.length+1)+(2*xs.length+1) by omega,run_add]
  unfold start
  rw [fill xs [] true]
  change run (2*xs.length+1) ⟨.restore z.2,[],z.1.reverse++[]⟩=_
  simpa only [List.append_nil,List.length_reverse,hlen,List.reverse_reverse] using drain z.1.reverse [] z.2

end Patience.Orders.FieldSearch.TernaryIterator
