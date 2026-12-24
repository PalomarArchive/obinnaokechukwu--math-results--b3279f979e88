module
public import Patience.OrdersSqrtSquareWireMachine

/-! # Source bit length from the actual padded cap word
The physical source bank is preserved. Its reversed copy is read from
the most significant end, high zeros are dropped, and retained bits
are reversed into a normalized value while a unary source width tape
is built. The all-zero convention uses the real one-bit zero word.
-/
@[expose] public section
namespace Patience.Orders.Query.RecipeLengthMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Wire := SqrtSquareWireMachine.Config

inductive Phase
  | wire | skip | keep | put (b : Bool) | count | zeroBit | zeroCount | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Bool
  | .wire => (0,false)
  | .skip => (1,false)
  | .keep => (2,false)
  | .put b => (3,b)
  | .count => (4,false)
  | .zeroBit => (5,false)
  | .zeroCount => (6,false)
  | .done => (7,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  wire : Wire
  count : List Unit
  out : Word
deriving DecidableEq, Repr

abbrev Control := Phase × SqrtSquareWireMachine.Phase

def control (c : Config) : Control := ⟨c.pc,c.wire.pc⟩

def step (c : Config) : Config :=
  match c.pc with
  | .wire =>
    if c.wire.pc=.done then {c with pc := .skip}
    else {c with wire := SqrtSquareWireMachine.step c.wire}
  | .skip =>
    match c.wire.rev with
    | [] => {c with pc := .zeroBit}
    | false::xs => {c with wire := {c.wire with rev := xs}}
    | true::_ => {c with pc := .keep}
  | .keep =>
    match c.wire.rev with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,wire := {c.wire with rev := xs}}
  | .put x => {c with pc := .count,out := x::c.out}
  | .count => {c with pc := .keep,count := ()::c.count}
  | .zeroBit => {c with pc := .zeroCount,out := false::c.out}
  | .zeroCount => {c with pc := .done,count := ()::c.count}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

def start (xs : Word) : Config := ⟨.wire,SqrtSquareWireMachine.start xs,[],[]⟩

theorem wire_stable (c : Wire) (h : c.pc=.done) (n : ℕ) :
    SqrtSquareWireMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtSquareWireMachine.run,SqrtSquareWireMachine.step,h] using ih

theorem wire_lift (n : ℕ) (c d : Wire) (h : SqrtSquareWireMachine.run n c=d) :
    Within n ⟨.wire,c,[],[]⟩ ⟨.wire,d,[],[]⟩ := by
  induction n generalizing c with
  | zero =>
    change c=d at h
    subst d
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases he : c.pc=.done
    · rw [wire_stable _ he] at h
      subst d
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,e⟩ := ih (SqrtSquareWireMachine.step c) h
      exact ⟨k+1,by omega,by simpa only [run,step,he,ite_false] using e⟩

theorem skip_high (n : ℕ) (xs kept : Word) :
    run n ⟨.skip,⟨.done,xs,[],List.replicate n false++kept⟩,[],[]⟩=
      ⟨.skip,⟨.done,xs,[],kept⟩,[],[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem scan (xs ys out : Word) (u : List Unit) :
    run (3*ys.length+1) ⟨.keep,⟨.done,xs,[],ys⟩,u,out⟩=
      ⟨.done,⟨.done,xs,[],[]⟩,List.replicate ys.length ()++u,ys.reverse++out⟩ := by
  induction ys generalizing u out with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons,show 3*(ys.length+1)+1=3+(3*ys.length+1) by omega,run_add]
    change run (3*ys.length+1) ⟨.keep,⟨.done,xs,[],ys⟩,()::u,y::out⟩=_
    rw [ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem value_append_zero (xs : Word) : value (xs++[false])=value xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [List.cons_append,value,ih]

theorem msb_true {w R : ℕ} (hl : 2^w≤R) (hh : R<2^(w+1)) :
    bits (w+1) R=bits w R++[true] := by
  obtain ⟨b,h⟩ := MultiplicationMachine.bits_snoc w R
  cases b with
  | true => exact h
  | false =>
    have e := value_bits hh
    rw [h,value_append_zero] at e
    have v := value_lt (bits w R)
    rw [bits_length,e] at v
    omega

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem physical_zero (w : ℕ) :
    Within (8*w+6) (start (bits w 0))
      ⟨.done,⟨.done,bits w 0,[],[]⟩,[()],[false]⟩ := by
  let xs := bits w 0
  have hw := SqrtSquareWireMachine.physical_square_wires xs
  have hl : xs.length=w := bits_length _ _
  have hr : xs.reverse=List.replicate w false := by simp only [xs,bits_zero,List.reverse_replicate]
  rw [hl,hr] at hw
  have h0 := wire_lift _ _ _ hw
  have h1 : step ⟨.wire,⟨.done,xs,[],List.replicate w false⟩,[],[]⟩=
      ⟨.skip,⟨.done,xs,[],List.replicate w false⟩,[],[]⟩ := rfl
  have hs := skip_high w xs []
  simp only [List.append_nil] at hs
  have h2 : run 3 ⟨.skip,⟨.done,xs,[],[]⟩,[],[]⟩=
      ⟨.done,⟨.done,xs,[],[]⟩,[()],[false]⟩ := rfl
  obtain ⟨k,hk,e⟩ := join (join (join h0 (one h1)) (show Within w _ _ from ⟨w,le_rfl,hs⟩))
    (show Within 3 _ _ from ⟨3,le_rfl,h2⟩)
  refine ⟨k,?_,?_⟩
  · unfold SqrtSquareWireMachine.price at hk
    omega
  · exact e

theorem physical_length {w R : ℕ} (hR : R<2^w) :
    Within (8*w+6) (start (bits w R))
      ⟨.done,⟨.done,bits w R,[],[]⟩,List.replicate (inputLength R) (),bits (inputLength R) R⟩ := by
  by_cases hp : R=0
  · subst R
    exact physical_zero w
  let ell := inputLength R
  have hr : 0<R := Nat.pos_of_ne_zero hp
  have he : ell≤w := Nat.log_lt_of_lt_pow hr.ne' hR
  obtain ⟨hlo,hhi⟩ := inputLength_bits hr
  change 2^(ell-1)≤R at hlo
  change R<2^ell at hhi
  have hpos : 0<ell := by unfold ell inputLength; omega
  let xs := bits w R
  let zs := bits (ell-1) R
  have elog : ell=(ell-1)+1 := by omega
  have heq : bits ell R=zs++[true] := by
    rw [elog] at hhi ⊢
    exact msb_true hlo hhi
  have stepWidth : ell+(w-ell)=w := by omega
  have hpad : bits w R=bits ell R++List.replicate (w-ell) false := by
    rw [SpanPacketMachine.high_zeros hhi,stepWidth]
  have hrev : xs.reverse=List.replicate (w-ell) false++true::zs.reverse := by
    change (bits w R).reverse=_
    rw [hpad,heq,List.reverse_append,List.reverse_replicate,List.reverse_append]
    rfl
  have hwire := SqrtSquareWireMachine.physical_square_wires xs
  simp only [xs,bits_length] at hwire
  rw [←show xs=bits w R from rfl,hrev] at hwire
  have h0 := wire_lift _ _ _ hwire
  have h1 : step ⟨.wire,⟨.done,xs,[],List.replicate (w-ell) false++true::zs.reverse⟩,[],[]⟩=
      ⟨.skip,⟨.done,xs,[],List.replicate (w-ell) false++true::zs.reverse⟩,[],[]⟩ := rfl
  have hs := skip_high (w-ell) xs (true::zs.reverse)
  have h2 : step ⟨.skip,⟨.done,xs,[],true::zs.reverse⟩,[],[]⟩=
      ⟨.keep,⟨.done,xs,[],true::zs.reverse⟩,[],[]⟩ := rfl
  have hs2 := scan xs (true::zs.reverse) [] []
  have hlen : (true::zs.reverse).length=ell := by simp only [List.length_cons,List.length_reverse,zs,bits_length]; omega
  have hr' : (true::zs.reverse).reverse=bits ell R := by rw [heq,List.reverse_cons,List.reverse_reverse]
  rw [hlen,hr',List.append_nil,List.append_nil] at hs2
  obtain ⟨k,hk,h⟩ := join (join (join (join h0 (one h1)) (show Within (w-ell) _ _ from ⟨_,le_rfl,hs⟩))
    (one h2)) (show Within (3*ell+1) _ _ from ⟨_,le_rfl,hs2⟩)
  exact ⟨k,by unfold SqrtSquareWireMachine.price at hk; omega,h⟩

end Patience.Orders.Query.RecipeLengthMachine
