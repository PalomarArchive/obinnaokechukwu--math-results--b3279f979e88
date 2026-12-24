module
public import Patience.OrdersRecipeTourTraceMachine
public import Patience.OrdersPreparedTensorBound

/-! # Physical three-way preparation of the actual factor-record tape
Each query consumes its own source factor tape. A finite multi-stack machine
reads each actual prepared symbol once, writes it separately to three
temporary stacks, then restores the three original tape orders. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedTapeCopiesMachine

abbrev Symbol := TensorStreamMachine.Symbol
abbrev Tape := List Symbol

inductive Lane | a | b | c
deriving DecidableEq, Repr, Fintype

inductive Phase
  | scan | writeA (x : Symbol) | writeB (x : Symbol) | writeC (x : Symbol)
  | reverse (k : Lane) | put (k : Lane) (x : Symbol) | done
deriving DecidableEq, Repr

abbrev Control := Fin 7 × Option Lane × Option Symbol

def control : Phase → Control
  | .scan => (0,none,none)
  | .writeA x => (1,none,some x)
  | .writeB x => (2,none,some x)
  | .writeC x => (3,none,some x)
  | .reverse k => (4,some k,none)
  | .put k x => (5,some k,some x)
  | .done => (6,none,none)

instance : Finite Phase := Finite.of_injective control (by
  intro x y h
  cases x <;> cases y <;> simp_all [control,Prod.ext_iff])

structure Banks where
  a : Tape
  b : Tape
  c : Tape
deriving DecidableEq, Repr

def Banks.get (v : Banks) : Lane → Tape
  | .a => v.a | .b => v.b | .c => v.c

def Banks.set (v : Banks) : Lane → Tape → Banks
  | .a,x => {v with a := x}
  | .b,x => {v with b := x}
  | .c,x => {v with c := x}

def Banks.empty : Banks := ⟨[],[],[]⟩

theorem Banks.get_set (v : Banks) (k : Lane) (x : Tape) : (v.set k x).get k=x := by
  cases k <;> rfl

theorem Banks.set_same (v : Banks) (k : Lane) : v.set k (v.get k)=v := by
  cases k <;> cases v <;> rfl

theorem Banks.set_set (v : Banks) (k : Lane) (x y : Tape) :
    (v.set k x).set k y=v.set k y := by cases k <;> rfl

structure Config where
  phase : Phase
  original : Tape
  save : Banks
  out : Banks
deriving DecidableEq, Repr

def nextLane : Lane → Phase
  | .a => .reverse .b | .b => .reverse .c | .c => .done

def step (c : Config) : Config :=
  match c.phase with
  | .scan =>
    match c.original with
    | [] => {c with phase := .reverse .a}
    | x::xs => {c with phase := .writeA x, original := xs}
  | .writeA x => {c with phase := .writeB x, save := c.save.set .a (x::c.save.a)}
  | .writeB x => {c with phase := .writeC x, save := c.save.set .b (x::c.save.b)}
  | .writeC x => {c with phase := .scan, save := c.save.set .c (x::c.save.c)}
  | .reverse k =>
    match c.save.get k with
    | [] => {c with phase := nextLane k}
    | x::xs => {c with phase := .put k x, save := c.save.set k xs}
  | .put k x => {c with phase := .reverse k, out := c.out.set k (x::c.out.get k)}
  | .done => c

def start (source : Tape) : Config := ⟨.scan,source,Banks.empty,Banks.empty⟩

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def price (n : ℕ) : ℕ := 10*n+4

theorem scan (xs : Tape) (s o : Banks) : run (4*xs.length+1) ⟨.scan,xs,s,o⟩ =
    ⟨.reverse .a,[],⟨xs.reverse++s.a,xs.reverse++s.b,xs.reverse++s.c⟩,o⟩ := by
  induction xs generalizing s with
  | nil => cases s; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 4*(xs.length+1)+1=4+(4*xs.length+1) by omega,run_add]
    change run (4*xs.length+1) ⟨.scan,xs,⟨x::s.a,x::s.b,x::s.c⟩,o⟩=_
    simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem reverse_bank (k : Lane) (xs : Tape) (s o : Banks) (p : Tape) :
    run (2*xs.length+1) ⟨.reverse k,p,s.set k xs,o⟩=
      ⟨nextLane k,p,s.set k [],o.set k (xs.reverse++o.get k)⟩ := by
  induction xs generalizing s o with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,List.reverse_nil,List.nil_append,Banks.set_same]
    simp [run,step,Banks.get_set]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    have e : run 2 ⟨.reverse k,p,s.set k (x::xs),o⟩ =
      ⟨.reverse k,p,s.set k xs,o.set k (x::o.get k)⟩ := by
        simp [run,step,Banks.get_set,Banks.set_set]
    rw [e,ih,Banks.get_set,Banks.set_set,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_three (xs : Tape) :
    run (price xs.length) (start xs)=⟨.done,[],Banks.empty,⟨xs,xs,xs⟩⟩ := by
  let r := xs.reverse
  have H0 := scan xs Banks.empty Banks.empty
  simp only [Banks.empty,List.append_nil] at H0
  have H1 := reverse_bank .a r ⟨r,r,r⟩ Banks.empty []
  have H2 := reverse_bank .b r ⟨[],r,r⟩ ⟨xs,[],[]⟩ []
  have H3 := reverse_bank .c r ⟨[],[],r⟩ ⟨xs,xs,[]⟩ []
  simp only [r,List.length_reverse,List.reverse_reverse,Banks.set,Banks.get,nextLane,Banks.empty,List.append_nil] at H1 H2 H3
  unfold price start Banks.empty
  rw [show 10*xs.length+4=((4*xs.length+1)+(2*xs.length+1)+(2*xs.length+1))+(2*xs.length+1) by omega,
    run_add ((4*xs.length+1)+(2*xs.length+1)+(2*xs.length+1)),
    run_add ((4*xs.length+1)+(2*xs.length+1)),run_add (4*xs.length+1),H0,H1,H2,H3]

theorem physical_prepared_three (w : ℕ) (fs : List Factor) :
    let t := TensorStreamMachine.prepared w fs
    run (price t.length) (start t)=⟨.done,[],Banks.empty,⟨t,t,t⟩⟩ := physical_three _

end Patience.Orders.Query.PreparedTapeCopiesMachine
