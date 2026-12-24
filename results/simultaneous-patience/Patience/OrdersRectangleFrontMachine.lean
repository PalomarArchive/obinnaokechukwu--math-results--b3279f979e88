module
public import Patience.OrdersPreservedCompareMachine

/-! # The actual raw rectangle front dispatch
The shared comparator has two scratch stacks; its data views name two
of the four physical input owners. The chosen minimum is a finite bank
name, never a copied word. The same bank is read for both index tests.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleFrontMachine

open Patience.Orders.Binary

abbrev Compare := PreservedCompareMachine.Config
abbrev BankWord := List Bool

inductive Lane where
  | rows | columns | rowIndex | columnIndex
deriving DecidableEq, Repr, Fintype

inductive Phase where
  | choose
  | testRow (useColumns : Bool)
  | testCol (useColumns rowIn : Bool)
  | done (useColumns rowIn colIn : Bool)
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 4 × Bool × Bool × Bool
  | .choose => (0,false,false,false)
  | .testRow c => (1,c,false,false)
  | .testCol c i => (2,c,i,false)
  | .done c i j => (3,c,i,j)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  rows : BankWord
  columns : BankWord
  rowIndex : BankWord
  columnIndex : BankWord
  pc : PreservedCompareMachine.Phase
  saveL : BankWord
  saveR : BankWord
deriving DecidableEq, Repr

abbrev Control := Phase × PreservedCompareMachine.Phase

def control (c : Config) : Control := ⟨c.phase,c.pc⟩

def target (useColumns : Bool) : Lane := if useColumns then .columns else .rows

def active : Phase → Option (Lane × Lane)
  | .choose => some (.rows,.columns)
  | .testRow c => some (.rowIndex,target c)
  | .testCol c _ => some (.columnIndex,target c)
  | .done .. => none

def next (p : Phase) (ge : Bool) : Phase :=
  match p with
  | .choose => .testRow ge
  | .testRow c => .testCol c (!ge)
  | .testCol c i => .done c i (!ge)
  | .done .. => p

def get (c : Config) : Lane → BankWord
  | .rows => c.rows
  | .columns => c.columns
  | .rowIndex => c.rowIndex
  | .columnIndex => c.columnIndex

def put (c : Config) (x : Lane) (xs : BankWord) : Config :=
  match x with
  | .rows => {c with rows := xs}
  | .columns => {c with columns := xs}
  | .rowIndex => {c with rowIndex := xs}
  | .columnIndex => {c with columnIndex := xs}

def view (c : Config) (p : Lane × Lane) : Compare :=
  ⟨c.pc,get c p.1,get c p.2,c.saveL,c.saveR⟩

def place (c : Config) (p : Lane × Lane) (q : Compare) : Config :=
  {put (put c p.1 q.left) p.2 q.right with pc := q.pc, saveL := q.saveL, saveR := q.saveR}

theorem place_view (c : Config) (p : Lane × Lane) : place c p (view c p)=c := by
  rcases p with ⟨x,y⟩
  cases c
  cases x <;> cases y <;> rfl

theorem view_place (c : Config) (p : Lane × Lane) (q : Compare) (h : p.1≠p.2) :
    view (place c p q) p=q := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> first | exact False.elim (h rfl) | cases q; rfl

theorem place_phase (c : Config) (p : Lane × Lane) (q : Compare) :
    (place c p q).phase=c.phase := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem place_pc (c : Config) (p : Lane × Lane) (q : Compare) :
    (place c p q).pc=q.pc := rfl

theorem place_place (c : Config) (p : Lane × Lane) (q r : Compare) :
    place (place c p q) p r=place c p r := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> rfl

def step (c : Config) : Config :=
  match active c.phase with
  | none => c
  | some p =>
    match c.pc with
    | .done b => {c with phase := next c.phase b, pc := .left false}
    | _ => place c p (PreservedCompareMachine.step (view c p))

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

theorem comparator_done (n : ℕ) (q : Compare) (b : Bool) (h : q.pc=.done b) :
    PreservedCompareMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [PreservedCompareMachine.run,PreservedCompareMachine.step,h] using ih

theorem compare_step (c : Config) (p : Lane × Lane) (q : Compare)
    (h : active c.phase=some p) (hd : p.1≠p.2)
    (hn : ∀ b, q.pc≠.done b) :
    step (place c p q)=place c p (PreservedCompareMachine.step q) := by
  simp only [step,place_phase,h,place_pc]
  generalize he : q.pc=r
  cases r <;> simp only [view_place c p q hd,place_place]

theorem lift_comparison (c : Config) (p : Lane × Lane) (q r : Compare)
    (h : active c.phase=some p) (hd : p.1≠p.2) (n : ℕ)
    (e : PreservedCompareMachine.run n q=r) :
    ∃ k≤n, run k (place c p q)=place c p r := by
  induction n generalizing q with
  | zero =>
    change q=r at e
    subst r
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases hb : ∃ b, q.pc=.done b
    · obtain ⟨b,hb⟩ := hb
      rw [comparator_done _ q b hb] at e
      subst r
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (PreservedCompareMachine.step q) e
      exact ⟨k+1,by omega,by simpa only [run,compare_step c p q h hd (fun b hf => hb ⟨b,hf⟩)] using he⟩

def frame (p : Phase) (ms ns is js : BankWord) : Config :=
  ⟨p,ms,ns,is,js,.left false,[],[]⟩

def start (w m n i j : ℕ) : Config :=
  frame .choose (bits w m) (bits w n) (bits w i) (bits w j)

theorem compare_frame (p : Phase) (q : Lane × Lane) (ms ns is js : BankWord)
    (h : active p=some q) (hd : q.1≠q.2)
    (w x y : ℕ) (hx : get (frame p ms ns is js) q.1=bits w x)
    (hy : get (frame p ms ns is js) q.2=bits w y) :
    ∃ n≤PreservedCompareMachine.price w+1,
      run n (frame p ms ns is js)=frame (next p (conditional w x y).1.2) ms ns is js := by
  let c := frame p ms ns is js
  let b := (conditional w x y).1.2
  let d : Compare := ⟨.done b,bits w x,bits w y,[],[]⟩
  have hs : view c q=PreservedCompareMachine.start (bits w x) (bits w y) := by
    change (⟨.left false, get (frame p ms ns is js) q.1, get (frame p ms ns is js) q.2,
      [],[]⟩ : Compare)=_
    rw [hx,hy]
    rfl
  obtain ⟨n,hn,e⟩ := lift_comparison c q (PreservedCompareMachine.start (bits w x) (bits w y))
    d h hd _ (PreservedCompareMachine.physical_conditional w x y)
  rw [←hs,place_view] at e
  have hnext : run 1 (place c q d)=frame (next p b) ms ns is js := by
    change step (place c q d)=_
    have e : place c q d={c with pc := .done b} := by
      have he := place_view c q
      rw [hs] at he
      rcases q with ⟨x,y⟩
      cases x <;> cases y <;>
        simpa only [place,put,d,PreservedCompareMachine.start] using
          congrArg (fun z : Config => {z with pc := .done b}) he
    rw [e]
    simp only [step,c,frame,h,next]
  exact ⟨n+1,by omega,join e hnext⟩

theorem front_input (w m n i j : ℕ) :
    ∃ ticks≤3*(PreservedCompareMachine.price w+1),
      let useColumns := (conditional w m n).1.2
      let N := if useColumns then n else m
      let rowIn := !(conditional w i N).1.2
      let colIn := !(conditional w j N).1.2
      run ticks (start w m n i j) =
        frame (.done useColumns rowIn colIn) (bits w m) (bits w n) (bits w i) (bits w j) := by
  let b := (conditional w m n).1.2
  let N := if b then n else m
  have hl (p : Phase) :
      get (frame p (bits w m) (bits w n) (bits w i) (bits w j)) (target b)=bits w N := by
    cases h : b <;> simp [target,get,frame,N,h]
  have hr : Lane.rowIndex≠target b := by cases b <;> simp [target]
  have hc : Lane.columnIndex≠target b := by cases b <;> simp [target]
  obtain ⟨s,hs,he⟩ := compare_frame .choose (.rows,.columns) (bits w m) (bits w n)
    (bits w i) (bits w j) rfl (by decide) w m n rfl rfl
  obtain ⟨t,ht,htEq⟩ := compare_frame (.testRow b) (.rowIndex,target b) (bits w m) (bits w n)
    (bits w i) (bits w j) rfl hr w i N rfl (hl _)
  obtain ⟨u,hu,huEq⟩ := compare_frame (.testCol b (!(conditional w i N).1.2))
    (.columnIndex,target b) (bits w m) (bits w n) (bits w i) (bits w j) rfl hc w j N rfl (hl _)
  exact ⟨s+t+u,by omega,join (join he htEq) huEq⟩

def result (c : Config) : Option (BankWord × Bool × Bool) :=
  match c.phase with
  | .done b i j => some (get c (target b),i,j)
  | _ => none

theorem front_input_spec (w m n i j : ℕ) :
    ∃ ticks≤3*(PreservedCompareMachine.price w+1),
      let c := run ticks (start w m n i j)
      result c=some (bits w (frontRun w m n i j).1.1,
        (frontRun w m n i j).1.2.1,(frontRun w m n i j).1.2.2) ∧
      c.rows=bits w m ∧ c.columns=bits w n ∧ c.rowIndex=bits w i ∧ c.columnIndex=bits w j ∧
      c.saveL=[] ∧ c.saveR=[] := by
  obtain ⟨k,hk,e⟩ := front_input w m n i j
  refine ⟨k,hk,?_⟩
  rw [e]
  simp only [frontRun,result,frame]
  cases (conditional w m n).1.2 <;> simp [get,target]

theorem physical_rectangle_front {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) :
    ∃ ticks≤24*w+12,
      let c := run ticks (start w m n i j)
      result c=some (bits w (min m n),decide (i<min m n),decide (j<min m n)) ∧
      c.rows=bits w m ∧ c.columns=bits w n ∧ c.rowIndex=bits w i ∧ c.columnIndex=bits w j ∧
      c.saveL=[] ∧ c.saveR=[] := by
  obtain ⟨k,hk,e⟩ := front_input_spec w m n i j
  rw [frontRun_spec hm hn hi hj] at e
  exact ⟨k,by unfold PreservedCompareMachine.price at hk; omega,e⟩

end Patience.Orders.Query.RectangleFrontMachine
