module
public import Patience.OrdersTensorTailRoute

/-! # Exact movement between the real mixed-radix remainder/address banks -/
@[expose] public section
namespace Patience.Orders.Query.TensorTailRoutePairMachine

open Patience.Orders.Binary

inductive Phase where
  | side (left : Bool) (pc : TensorTailRouteMachine.Phase) | done
deriving DecidableEq, Repr

instance : Finite Phase := Finite.of_injective
  (fun p => match p with | .side l pc => some (l,pc) | .done => none)
  (by intro a b h; cases a <;> cases b <;> simp_all)

structure Config where
  phase : Phase
  body : RadixFactorHeadMachine.Config
  work : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × RadixFactorHeadMachine.Control

def control (c : Config) : Control := ⟨c.phase,RadixFactorHeadMachine.control c.body⟩

def read (l : Bool) (body : RadixFactorHeadMachine.Config) (pc : TensorTailRouteMachine.Phase)
    (work : List Bool) : TensorTailRouteMachine.Config :=
  ⟨pc,RadixFactorHeadMachine.raw l body,TensorRemainderPairMachine.bank l body,work⟩

def write (l : Bool) (body : RadixFactorHeadMachine.Config) (z : TensorTailRouteMachine.Config) : Config :=
  ⟨.side l z.pc,RadixFactorHeadMachine.setRaw l (TensorRemainderPairMachine.write l body z.rem) z.raw,z.work⟩

theorem read_write (l : Bool) (body : RadixFactorHeadMachine.Config) (z : TensorTailRouteMachine.Config) :
    read l (write l body z).body z.pc z.work=z := by cases l <;> cases z <;> rfl

theorem write_write (l : Bool) (body : RadixFactorHeadMachine.Config) (a b : TensorTailRouteMachine.Config) :
    write l (write l body a).body b=write l body b := by cases l <;> rfl

def step (c : Config) : Config :=
  match c.phase with
  | .side true .done => {c with phase := .side false .clear}
  | .side false .done => {c with phase := .done}
  | .side l p => write l c.body (TensorTailRouteMachine.step (read l c.body p c.work))
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem done_stable (n : ℕ) (q : TensorTailRouteMachine.Config) (h : q.pc=.done) :
    TensorTailRouteMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [TensorTailRouteMachine.run,TensorTailRouteMachine.step,h] using ih

theorem lift_side (n : ℕ) (l : Bool) (c : RadixFactorHeadMachine.Config) (z q : TensorTailRouteMachine.Config)
    (h : TensorTailRouteMachine.run n z=q) : ∃ k≤n, run k (write l c z)=write l c q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (write l c) h⟩
  | succ n ih =>
    by_cases hp : z.pc=.done
    · exact ⟨0,Nat.zero_le _,congrArg (write l c) ((done_stable (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (TensorTailRouteMachine.step z) h
      have hs : step (write l c z)=write l c (TensorTailRouteMachine.step z) := by
        rcases z with ⟨p,raw,rem,t⟩
        cases p <;> cases l <;> first | exact False.elim (hp rfl) |
          simp only [step,write,read,RadixFactorHeadMachine.setRaw,TensorRemainderPairMachine.write,
            RadixFactorHeadMachine.raw,TensorRemainderPairMachine.bank,RadixFactorHeadMachine.divBank,
            RadixFactorHeadMachine.setDivBank,ite_true,ite_false,Bool.false_eq_true]
      exact ⟨k+1,by omega,by simpa only [run,hs] using e⟩

def before (l : Bool) (c : RadixFactorHeadMachine.Config) : Config := ⟨.side l .clear,c,[]⟩

def after (l : Bool) (c : RadixFactorHeadMachine.Config) : RadixFactorHeadMachine.Config :=
  RadixFactorHeadMachine.setRaw l (TensorRemainderPairMachine.write l c [])
    (TensorRemainderPairMachine.bank l c)

def cleaned (c : RadixFactorHeadMachine.Config) : RadixFactorHeadMachine.Config := after false (after true c)

theorem before_write (l : Bool) (c : RadixFactorHeadMachine.Config) :
    write l c (read l c .clear [])=before l c := by
  rcases c with ⟨p,a,b,d,x,y,t,f⟩
  cases x
  cases y
  cases l <;> rfl

theorem side_input (l : Bool) (c : RadixFactorHeadMachine.Config) :
    ∃ k≤TensorTailRouteMachine.price (RadixFactorHeadMachine.raw l c)
        (TensorRemainderPairMachine.bank l c)+1,
      run k (before l c)=
        if l then before false (after l c) else ⟨.done,after l c,[]⟩ := by
  let z := read l c .clear []
  let q : TensorTailRouteMachine.Config := ⟨.done,TensorRemainderPairMachine.bank l c,[],[]⟩
  have he : TensorTailRouteMachine.run (TensorTailRouteMachine.price (RadixFactorHeadMachine.raw l c)
      (TensorRemainderPairMachine.bank l c)) z=q := TensorTailRouteMachine.route_input ..
  obtain ⟨k,hk,e⟩ := lift_side _ l c z q he
  rw [show write l c z=before l c from before_write l c] at e
  refine ⟨k+1,Nat.add_le_add_right hk 1,?_⟩
  rw [run_add k 1,e]
  cases l <;> rfl

theorem exact_tail_routes {w : ℕ} (c : RadixFactorHeadMachine.Config) (i j : ℕ)
    (hl : c.divL.remainder=bits w i) (hr : c.divR.remainder=bits w j) :
    (∃ n≤c.rawL.length+4*w+4, run n (before true c)=before false (after true c)) ∧
    (∃ m≤c.rawR.length+4*w+4, run m (before false (after true c))=⟨.done,cleaned c,[]⟩) ∧
    (cleaned c).rawL=bits w i ∧ (cleaned c).rawR=bits w j ∧
      (cleaned c).divL.remainder=[] ∧ (cleaned c).divR.remainder=[] ∧ (cleaned c).factor=c.factor := by
  obtain ⟨n,hn,h⟩ := side_input true c
  obtain ⟨m,hm,e⟩ := side_input false (after true c)
  have bL : TensorRemainderPairMachine.bank true c=bits w i := hl
  have bR : TensorRemainderPairMachine.bank false (after true c)=bits w j := hr
  have rL : RadixFactorHeadMachine.raw true c=c.rawL := rfl
  have rR : RadixFactorHeadMachine.raw false (after true c)=c.rawR := rfl
  rw [rL,bL] at hn
  rw [rR,bR] at hm
  simp only [TensorTailRouteMachine.price,bits_length] at hn hm
  exact ⟨⟨n,by omega,h⟩,⟨m,by omega,e⟩,hl,hr,rfl,rfl,rfl⟩

end Patience.Orders.Query.TensorTailRoutePairMachine
