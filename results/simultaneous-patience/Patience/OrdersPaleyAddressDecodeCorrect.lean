module
public import Patience.OrdersPaleyAddressDecodeLoop

/-! # Exact binaryDecode and canonical Paley operand representation -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAddressDecodeMachine

open Patience.Orders.Binary
open Patience.Orders.FieldSearch

def finishDigits (dividend divisor : List Bool) (out : List K) : Config :=
  ⟨.done true,[],[],DivisionMachine.start dividend divisor,[],out⟩

theorem digits3_step {w n : ℕ} (hw : 3<2^w) (hn : n<2^w) (a : ℕ) :
    (digits3 w (a+1) n).1=Fin.cons ((n%3 : ℕ) : K) (digits3 w a (n/3)).1 := by
  rw [digits3,pairAddress_spec hn (by decide : 0<3) hw]

/-- Exact earlier digits3 recursion on physical fixed-width binary words.
No allocation or array indexing is implicit in digit exposure. -/
theorem digits3_input {w : ℕ} (hw : 3<2^w) (a n : ℕ) (hn : n<2^w) (work out : List K) :
    ∃ k≤a*digitPrice w+2*(a+work.length)+2,
      run k (ready (bits w n).reverse (bits (w+1) 3) (List.replicate a ()) work out) =
      finishDigits (bits w (n/3^a)).reverse (bits (w+1) 3)
        (work.reverse++TernaryIterator.encode (digits3 w a n).1++out) := by
  induction a generalizing n work out with
  | zero =>
    let c := ready (bits w n).reverse (bits (w+1) 3) [] work out
    let s := {c with phase := .reverseOut}
    have e : run 1 c=s := rfl
    refine ⟨1+(2*work.length+1),?_ ,?_⟩
    · simp; omega
    · change run (1+(2*work.length+1)) c=_
      rw [run_add 1 (2*work.length+1),e]
      have e' := reverse_output work c
      change run (2*work.length+1) s=_
      rw [show s={c with phase := .reverseOut,work := work} from rfl,e']
      simp [finishDigits,c,ready,digits3,TernaryIterator.encode]
  | succ a ih =>
    have hq : n/3<2^w := (Nat.div_le_self _ _).trans_lt hn
    obtain ⟨k,hk,ek⟩ := one_digit hw hn (List.replicate a ()) work out
    obtain ⟨j,hj,ej⟩ := ih (n/3) hq (((n%3 : ℕ) : K)::work) out
    refine ⟨k+j,?_ ,?_⟩
    · rw [Nat.succ_mul]
      simp only [List.length_cons] at hj
      omega
    · rw [run_add k j]
      change run j (run k (ready (bits w n).reverse (bits (w+1) 3)
        (()::List.replicate a ()) work out))=_
      rw [ek,ej,digits3_step hw hn,TernaryIterator.encode_cons]
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,←Nat.div_div_eq_div_mul,pow_succ']

def decodePrice (w a : ℕ) : ℕ := 5*w+3*a+6+a*digitPrice w

/-- This source input is already a Fin address. No out-of-range branch
is invented or excluded by a hidden machine proof. The fitting premise
is the explicit width guarantee for the physically supplied address. -/
theorem binaryDecode_input {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a+1)) (hx : x.val<2^w) :
    ∃ k≤decodePrice w a,
      let c := run k (start (bits w x.val) (List.replicate a ()))
      c.phase=.done (binaryDecode w a x).1.isSome ∧ c.input=[] ∧ c.count=[] ∧ c.work=[] ∧
        result c=(binaryDecode w a x).1.map TernaryIterator.encode := by
  have hwp : 0<w := by by_contra! h; interval_cases w; simp at hw
  revert hx
  refine Fin.cases ?_ (fun z => ?_) x
  · intro _
    refine ⟨5*w+a+4,by unfold decodePrice; omega,?_⟩
    have e := seed_infinity w (List.replicate a ())
    rw [List.length_replicate] at e
    simp only [Fin.val_zero,binaryDecode,finSuccEquiv_zero,Option.isSome_none,Option.map_none,e]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro hz
    have hp : 0<z.succ.val := by simp
    have hn : z.val<2^w := (Nat.le_succ z.val).trans_lt (by simpa only [Fin.val_succ] using hz)
    have hs := seed_positive hwp hz hp (List.replicate a ())
    rw [show z.succ.val-1=z.val by simp] at hs
    obtain ⟨r,hr,er⟩ := digits3_input hw a z.val hn [] []
    refine ⟨3*w+4+r,?_ ,?_⟩
    · simp only [List.length_nil,Nat.add_zero] at hr
      unfold decodePrice
      omega
    · change let c := run (3*w+4+r) (start (bits w z.succ.val) (List.replicate a ())); _
      rw [run_add (3*w+4) r,hs,er]
      simp only [binaryDecode,finSuccEquiv_succ,Option.isSome_some,Option.map_some]
      exact ⟨rfl,rfl,rfl,rfl,by simp [finishDigits,result]⟩

theorem binaryDecode_eq_decodeWord_fitting {w a : ℕ} (hw : 3<2^w)
    (x : Fin (3^a+1)) (hx : x.val<2^w) : (binaryDecode w a x).1=decodeWord a x := by
  revert hx
  refine Fin.cases ?_ (fun z => ?_) x
  · intro _
    rfl
  · intro hz
    have hn : z.val<2^w := (Nat.le_succ z.val).trans_lt (by simpa only [Fin.val_succ] using hz)
    simp [binaryDecode,decodeWord,Equiv.trans_apply,finSuccEquiv_succ,digits3_decode hw z hn]
    rfl

theorem decodeWord_input {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a+1)) (hx : x.val<2^w) :
    ∃ k≤decodePrice w a,
      let c := run k (start (bits w x.val) (List.replicate a ()))
      c.phase=.done (decodeWord a x).isSome ∧ c.input=[] ∧ c.count=[] ∧ c.work=[] ∧
        result c=(decodeWord a x).map TernaryIterator.encode := by
  simpa only [binaryDecode_eq_decodeWord_fitting hw x hx] using binaryDecode_input hw x hx

end Patience.Orders.Query.PaleyAddressDecodeMachine
