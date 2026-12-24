module
public import Patience.OrdersTensorStreamHeadCorrect

/-! # Physical removal of the extra binary tail digit
The long divider returns a w+1 bit little-endian remainder. Its last
bit must be removed before it can be the next w-bit input. This
machine moves bits to a temporary stack, pops only that high zero,
and restores all remaining bits to the original physical bank.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorRemainderMachine

open Patience.Orders.Binary

inductive Phase where
  | read | save (b : Bool) | trim | restore | put (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 7 × Bool
  | .read => (0,false) | .save b => (1,b) | .trim => (2,false)
  | .restore => (3,false) | .put b => (4,b) | .done => (5,false) | .invalid => (6,false)

instance : Finite Phase := Finite.of_injective phaseCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  original : List Bool
  temp : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.phase,c.original,c.temp with
  | .read,[],_ => {c with phase := .trim}
  | .read,b::bs,_ => {c with phase := .save b,original := bs}
  | .save b,_,ts => {c with phase := .read,temp := b::ts}
  | .trim,_,false::ts => {c with phase := .restore,temp := ts}
  | .trim,_,_ => {c with phase := .invalid}
  | .restore,_,[] => {c with phase := .done}
  | .restore,_,b::ts => {c with phase := .put b,temp := ts}
  | .put b,bs,_ => {c with phase := .restore,original := b::bs}
  | _,_,_ => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def price (w : ℕ) : ℕ := 4*w+5

theorem reverse_transfer (xs ts : List Bool) :
    run (2*xs.length+1) ⟨.read,xs,ts⟩=⟨.trim,[],xs.reverse++ts⟩ := by
  induction xs generalizing ts with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.read,bs,b::ts⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_transfer (bs ts : List Bool) :
    run (2*ts.length+1) ⟨.restore,bs,ts⟩=⟨.done,ts.reverse++bs,[]⟩ := by
  induction ts generalizing bs with
  | nil => rfl
  | cons b ts ih =>
    rw [List.length_cons,show 2*(ts.length+1)+1=2+(2*ts.length+1) by omega,run_add]
    change run (2*ts.length+1) ⟨.restore,b::bs,ts⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem bits_high_zero {w n : ℕ} (h : n<2^w) :
    bits (w+1) n=bits w n++[false] := by
  induction w generalizing n with
  | zero =>
    have hz : n=0 := by simpa using (Nat.lt_one_iff.mp (by simpa using h))
    subst n
    decide
  | succ w ih =>
    have hn : n/2<2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    change (decide (n%2=1)::bits (w+1) (n/2))=(decide (n%2=1)::bits w (n/2))++[false]
    rw [ih hn]
    rfl

theorem canonical_input {w n : ℕ} (h : n<2^w) :
    run (price w) ⟨.read,bits (w+1) n,[]⟩=⟨.done,bits w n,[]⟩ := by
  let bs := bits w n
  have h1 := reverse_transfer (bits (w+1) n) []
  rw [bits_length,List.append_nil] at h1
  have hr : (bits (w+1) n).reverse=false::bs.reverse := by
    rw [bits_high_zero h,List.reverse_append]
    rfl
  rw [hr] at h1
  have h2 : run 1 ⟨.trim,[],false::bs.reverse⟩=⟨.restore,[],bs.reverse⟩ := rfl
  have h3 := restore_transfer [] bs.reverse
  rw [List.length_reverse,show bs.length=w from bits_length ..,List.reverse_reverse,List.append_nil] at h3
  rw [show price w=(2*(w+1)+1)+1+(2*w+1) by unfold price; omega,
    run_add ((2*(w+1)+1)+1) (2*w+1),run_add (2*(w+1)+1) 1,h1,h2,h3]

end Patience.Orders.Query.TensorRemainderMachine
