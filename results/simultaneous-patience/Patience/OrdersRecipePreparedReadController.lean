module
public import Patience.OrdersRecipePreparedSingleRead

/-! # Fixed controller for the three physical prepared Tour reads
The controller moves a real record and a separately copied factor tape into
each actual resized query. Each completed read returns one finite Boolean and
two residual bit stacks, parked in fixed disjoint registers. This definition
deliberately composes the checked staged tensor executions, rather than
pretending they are one atomic regular Lean execution. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedReadController

open Patience.Orders.Binary Patience.TourOracle

abbrev Word := List Bool
abbrev Tape := PreparedTapeCopiesMachine.Tape
abbrev Read := RecipeTourFirstReadMachine.Read
abbrev Load := RecipePreparedQueryLoadMachine.Config
abbrev ReadBlock := RecipeTourRecordsMachine.Block
abbrev Terminal := RecipePreparedSingleRead.Terminal

structure Job where
  address : Read
  tape : Tape
deriving DecidableEq, Repr

inductive Queue
  | nil
  | once (a : Job)
  | twice (a b : Job)
  | thrice (a b c : Job)
deriving DecidableEq, Repr

def Queue.pop : Queue → Option (Job × Queue)
  | .nil => none
  | .once a => some (a,.nil)
  | .twice a b => some (a,.once b)
  | .thrice a b c => some (a,.twice b c)

structure Banked where
  bit : Bool
  left : Word
  right : Word
deriving DecidableEq, Repr

inductive Spent
  | nil
  | once (a : Banked)
  | twice (a b : Banked)
  | thrice (a b c : Banked)
deriving DecidableEq, Repr

def Spent.push : Spent → Banked → Option Spent
  | .nil,a => some (.once a)
  | .once a,b => some (.twice a b)
  | .twice a b,c => some (.thrice a b c)
  | .thrice ..,_ => none

def Spent.bits : Spent → List Bool
  | .nil => []
  | .once a => [a.bit]
  | .twice a b => [a.bit,b.bit]
  | .thrice a b c => [a.bit,b.bit,c.bit]

inductive State
  | route (template : Word) (records : ReadBlock) (tapes : PreparedTapeCopiesMachine.Banks)
  | waiting (template : Word) (jobs : Queue) (spent : Spent) (unused : PreparedTapeCopiesMachine.Banks)
  | loaded (jobs : Queue) (spent : Spent) (unused : PreparedTapeCopiesMachine.Banks) (load : Load)
  | receive (template : Word) (jobs : Queue) (spent : Spent) (unused : PreparedTapeCopiesMachine.Banks)
      (terminal : Terminal)
  | done (template : Word) (spent : Spent) (unused : PreparedTapeCopiesMachine.Banks)
deriving DecidableEq, Repr

def step : State → State
  | .route z .nil p => .waiting z .nil .nil p
  | .route z (.once a) p => .waiting z (.once ⟨a,p.a⟩) .nil {p with a := []}
  | .route z (.twice a b) p => .waiting z (.twice ⟨a,p.a⟩ ⟨b,p.b⟩) .nil {p with a := [], b := []}
  | .route z (.thrice a b c) p => .waiting z (.thrice ⟨a,p.a⟩ ⟨b,p.b⟩ ⟨c,p.c⟩) .nil
      PreparedTapeCopiesMachine.Banks.empty
  | .waiting z qs s p =>
    match qs.pop with
    | none => .done z s p
    | some (a,rest) => .loaded rest s p (RecipePreparedQueryLoadMachine.start a.tape z a.address)
  | .receive z qs s p (.answer b l r) =>
    match s.push ⟨b,l,r⟩ with
    | none => .receive z qs s p (.answer b l r)
    | some s' => .waiting z qs s' p
  | q => q

def terminalSpent : State → Option Spent
  | .done _ s _ => some s
  | _ => none

def addressJob (u w : ℕ) (fs : List Factor) (a : Address) : Job :=
  ⟨RecipeTourFirstReadMachine.encode u a,TensorStreamMachine.prepared w fs⟩

def queue (u w : ℕ) (fs : List Factor) : List Address → Queue
  | [a] => .once (addressJob u w fs a)
  | [a,b] => .twice (addressJob u w fs a) (addressJob u w fs b)
  | [a,b,c] => .thrice (addressJob u w fs a) (addressJob u w fs b) (addressJob u w fs c)
  | _ => .nil

def unused (w n : ℕ) (fs : List Factor) : PreparedTapeCopiesMachine.Banks :=
  let t := TensorStreamMachine.prepared w fs
  ⟨if n=0 then t else [],if n≤1 then t else [],if n≤2 then t else []⟩

def banked (w : ℕ) (fs : List Factor) (a : Address) : Banked :=
  ⟨answerAt (oracle fs) a,bits w (RecipePreparedSingleRead.finishedLeft fs a.1),
    bits w (RecipePreparedSingleRead.finishedLeft fs a.2)⟩

def answer (b : Banked) : Terminal := .answer b.bit b.left b.right

theorem physical_route {u w : ℕ} (fs : List Factor) (z : Word) (b : ReadBlock) (xs : List Address)
    (hb : RecipeTourRecordsMachine.view b=xs.map (RecipeTourFirstReadMachine.encode u)) :
    let t := TensorStreamMachine.prepared w fs
    step (.route z b ⟨t,t,t⟩)=.waiting z (queue u w fs xs) .nil (unused w xs.length fs) := by
  rcases xs with _|⟨a,_|⟨c,_|⟨d,_|⟨e,xs⟩⟩⟩⟩
  all_goals cases b <;> simp [RecipeTourRecordsMachine.view] at hb
  all_goals simp_all [step,queue,unused,addressJob,PreparedTapeCopiesMachine.Banks.empty]

/-- A physical read consumes a loader input and supplies exactly the finite
receive state. Every non-metadata substage is the verified actual witness. -/
inductive JobRun (u w : ℕ) (fs : List Factor) : State → State → ℕ → Prop
  | execute (z : Word) (s : Spent) (p : PreparedTapeCopiesMachine.Banks) (q : Queue)
      (i j : ℕ) (b : Bool) (n : ℕ)
      (h : RecipePreparedSingleRead.Executed u w fs z i j b n) :
    JobRun u w fs
      (.loaded q s p (RecipePreparedQueryLoadMachine.start (TensorStreamMachine.prepared w fs)
        z ⟨bits u i,bits u j⟩))
      (.receive z q s p (.answer b (bits w (RecipePreparedSingleRead.finishedLeft fs i))
        (bits w (RecipePreparedSingleRead.finishedLeft fs j)))) n

/-- Exact executions of the finite-stage controller. One actual dispatch and
one actual receipt transition bracket each actual clocked read. -/
inductive Executed (u w : ℕ) (fs : List Factor) : State → State → ℕ → Prop where
  | stop (z : Word) (s : Spent) (p : PreparedTapeCopiesMachine.Banks) :
      Executed u w fs (.waiting z .nil s p) (.done z s p) 1
  | next {c d e f g : State} {n k : ℕ}
      (dispatch : step c=d) (job : JobRun u w fs d e n)
      (receive : step e=f) (tail : Executed u w fs f g k) :
      Executed u w fs c g (1+n+1+k)

def controllerPrice (u w : ℕ) (fs : List Factor) (n : ℕ) : ℕ :=
  n*(RecipePreparedSingleRead.price u w fs+2)+1

abbrev InBounds (u : ℕ) (fs : List Factor) (xs : List Address) :=
  ∀ a∈xs, a.1<2^u ∧ a.2<2^u ∧ a.1<width fs ∧ a.2<width fs

theorem at_head {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (z : Word) (hz : z.length=w) (s : Spent) (p : PreparedTapeCopiesMachine.Banks)
    (q : Queue) (a : Address) (ha : InBounds u fs [a]) :
    ∃ n≤RecipePreparedSingleRead.price u w fs, JobRun u w fs
      (.loaded q s p (RecipePreparedQueryLoadMachine.start (addressJob u w fs a).tape z
        (addressJob u w fs a).address))
      (.receive z q s p (answer (banked w fs a))) n := by
  obtain ⟨hi,hj,hI,hJ⟩ := ha a (by simp)
  obtain ⟨n,hn,he⟩ := RecipePreparedSingleRead.physical_read hw fs hF z hz
    ⟨a.1,hI⟩ ⟨a.2,hJ⟩ hi hj
  exact ⟨n,hn,JobRun.execute _ _ _ _ _ _ _ _ he⟩

theorem empty_run (u w : ℕ) (fs : List Factor) (z : Word) (s : Spent)
    (p : PreparedTapeCopiesMachine.Banks) :
    Executed u w fs (.waiting z .nil s p) (.done z s p) (controllerPrice u w fs 0) := by
  simpa [controllerPrice] using Executed.stop (u:=u) (w:=w) (fs:=fs) z s p

theorem add_read {u w : ℕ} {fs : List Factor} {z : Word} {s s' : Spent}
    {p : PreparedTapeCopiesMachine.Banks} {q rest : Queue} {a : Address} {b : State} {n k m : ℕ}
    (pop : q.pop=some (addressJob u w fs a,rest))
    (push : s.push (banked w fs a)=some s') (hn : n≤RecipePreparedSingleRead.price u w fs)
    (h : JobRun u w fs (.loaded rest s p (RecipePreparedQueryLoadMachine.start
      (addressJob u w fs a).tape z (addressJob u w fs a).address))
      (.receive z rest s p (answer (banked w fs a))) n)
    (hk : k≤controllerPrice u w fs m)
    (tail : Executed u w fs (.waiting z rest s' p) b k) :
    ∃ c≤controllerPrice u w fs (m+1), Executed u w fs (.waiting z q s p) b c := by
  have E0 : step (.waiting z q s p)=.loaded rest s p (RecipePreparedQueryLoadMachine.start
      (addressJob u w fs a).tape z (addressJob u w fs a).address) := by simp [step,pop]
  have E1 : step (.receive z rest s p (answer (banked w fs a)))=.waiting z rest s' p := by
    cases e : banked w fs a with
    | mk b l r => rw [e] at push; simp [step,answer,push]
  have hl : 1+n+1+k≤controllerPrice u w fs (m+1) := by
    simp only [controllerPrice,Nat.add_mul,Nat.one_mul] at hk ⊢
    omega
  exact ⟨_,hl,Executed.next E0 h E1 tail⟩


def Spent.n : Spent → ℕ
  | .nil => 0 | .once _ => 1 | .twice .. => 2 | .thrice .. => 3

theorem physical_push (s : Spent) (b : Banked) (h : s.n<3) :
    ∃ s', s.push b=some s' ∧ s'.n=s.n+1 ∧ s'.bits=s.bits++[b.bit] := by
  cases s <;> first
    | exact ⟨_,rfl,rfl,rfl⟩
    | exact False.elim ((by decide : ¬3<3) h)

theorem queue_head {u w : ℕ} (fs : List Factor) (a : Address) (as : List Address)
    (h : (a::as).length≤3) :
    (queue u w fs (a::as)).pop=some (addressJob u w fs a,queue u w fs as) := by
  rcases as with _|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩
  all_goals first | rfl | (simp at h; omega)

theorem physical_reads {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (z : Word) (hz : z.length=w) (p : PreparedTapeCopiesMachine.Banks) (xs : List Address)
    (hb : InBounds u fs xs) (s : Spent) (hl : xs.length+s.n≤3) :
    ∃ n≤controllerPrice u w fs xs.length, ∃ out : Spent,
      Executed u w fs (.waiting z (queue u w fs xs) s p) (.done z out p) n ∧
      out.bits=s.bits++xs.map (answerAt (oracle fs)) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨_,le_rfl,s,empty_run u w fs z s p,by simp⟩
  | cons a as ih =>
    have ha : InBounds u fs [a] := by
      intro b he
      rw [List.mem_singleton] at he
      subst b
      exact hb a List.mem_cons_self
    have ht : InBounds u fs as := fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    have hlen : (a::as).length≤3 := by omega
    have hs : s.n<3 := by simp only [List.length_cons] at hl; omega
    obtain ⟨s',ep,en,eb⟩ := physical_push s (banked w fs a) hs
    have hl' : as.length+s'.n≤3 := by simp only [List.length_cons] at hl; omega
    obtain ⟨k,hk,out,ho,bo⟩ := ih ht s' hl'
    obtain ⟨n,hn,he⟩ := at_head hw fs hF z hz s p (queue u w fs as) a ha
    obtain ⟨q,hq,h⟩ := add_read (queue_head (u:=u) (w:=w) fs a as hlen) ep hn he hk ho
    exact ⟨q,hq,out,h,by simp [bo,eb,banked,List.append_assoc]⟩

theorem view_length_le_three (b : ReadBlock) : (RecipeTourRecordsMachine.view b).length≤3 := by
  cases b <;> simp [RecipeTourRecordsMachine.view]

structure Complete (u w : ℕ) (fs : List Factor) (xs : List Address) (z : Word)
    (b : ReadBlock) (out : Spent) (n : ℕ) : Prop where
  copies :
    let t := TensorStreamMachine.prepared w fs
    PreparedTapeCopiesMachine.run (PreparedTapeCopiesMachine.price t.length)
      (PreparedTapeCopiesMachine.start t)=⟨.done,[],PreparedTapeCopiesMachine.Banks.empty,⟨t,t,t⟩⟩
  route :
    let t := TensorStreamMachine.prepared w fs
    step (.route z b ⟨t,t,t⟩)=.waiting z (queue u w fs xs) .nil (unused w xs.length fs)
  loop : Executed u w fs (.waiting z (queue u w fs xs) .nil (unused w xs.length fs))
    (.done z out (unused w xs.length fs)) n

theorem physical_prepared_transcript {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (z : Word) (hz : z.length=w) (b : ReadBlock) (xs : List Address)
    (hb : RecipeTourRecordsMachine.view b=xs.map (RecipeTourFirstReadMachine.encode u))
    (hxs : InBounds u fs xs) :
    ∃ n≤controllerPrice u w fs xs.length, ∃ out : Spent, Complete u w fs xs z b out n ∧
      out.bits=xs.map (answerAt (oracle fs)) := by
  have hlen := view_length_le_three b
  rw [hb,List.length_map] at hlen
  obtain ⟨n,hn,out, he,bo⟩ := physical_reads hw fs hF z hz (unused w xs.length fs) xs hxs
    .nil (by simpa [Spent.n] using hlen)
  exact ⟨n,hn,out,⟨PreparedTapeCopiesMachine.physical_prepared_three w fs,physical_route fs z b xs hb,he⟩,bo⟩

def totalPrice (u w : ℕ) (fs : List Factor) : ℕ :=
  PreparedTapeCopiesMachine.price (TensorStreamMachine.prepared w fs).length+1+controllerPrice u w fs 3

theorem total_charge {u w : ℕ} {fs : List Factor} {xs : List Address}
    {b : ReadBlock} {n : ℕ}
    (hn : n≤controllerPrice u w fs xs.length)
    (hb : RecipeTourRecordsMachine.view b=xs.map (RecipeTourFirstReadMachine.encode u)) :
    PreparedTapeCopiesMachine.price (TensorStreamMachine.prepared w fs).length+1+n≤totalPrice u w fs := by
  have hlen := view_length_le_three b
  rw [hb,List.length_map] at hlen
  apply Nat.add_le_add_left
  apply hn.trans
  unfold controllerPrice
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _


theorem physical_readBitsRun {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (z : Word) (hz : z.length=w) (b : ReadBlock) (xs : List Address)
    (hb : RecipeTourRecordsMachine.view b=xs.map (RecipeTourFirstReadMachine.encode u))
    (hxs : InBounds u fs xs) (T : ℕ) (hmax : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤T) :
    let inside : InOrder (width fs) xs := fun a ha => (hxs a ha).2.2
    ∃ n≤controllerPrice u w fs xs.length, ∃ out : Spent, Complete u w fs xs z b out n ∧
      out.bits=(readBitsRun w fs (radices fs) rfl hF xs inside).1 := by
  intro inside
  obtain ⟨n,hn,out,hcomplete,eh⟩ := physical_prepared_transcript hw fs hF z hz b xs hb hxs
  exact ⟨n,hn,out,hcomplete,
    eh.trans (readBitsRun_spec w T hw fs (radices fs) rfl hF hmax xs inside).1.symm⟩

end Patience.Orders.Query.RecipePreparedReadController
