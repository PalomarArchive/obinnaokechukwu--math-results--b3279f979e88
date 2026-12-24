module
public import Patience.OrdersBinaryWord

/-! # A counted binary subtract-and-select cell
The single-gate interpreter charges once at each NOT/AND/OR instruction.
The second output of a full subtraction is the unsigned borrow predicate. -/
@[expose] public section
namespace Patience.Orders.Binary

def gate (v : Bool) : StateM ℕ Bool := fun s => (v,s+1)
def mx (a b : Bool) : StateM ℕ Bool := do
  let p ← gate (a || b); let t ← gate (a && b); let u ← gate (!t); gate (p && u)
def countedCell (a b c : Bool) : StateM ℕ (Bool × Bool) := do
  let x ← mx a b; let y ← mx x c
  let z ← gate (!a); let p ← gate (z && b); let v ← gate (!x); let s ← gate (v && c)
  let d ← gate (p || s); return (y,d)

theorem countedCell_spec : ∀ a b c : Bool,(countedCell a b c).run 0=(cell a b c,13) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

def measuredSub : List Bool → List Bool → Bool → (List Bool × Bool) × ℕ
  | a::as,b::bs,c =>
    let d := (countedCell a b c).run 0
    let e := measuredSub as bs d.1.2
    ((d.1.1::e.1.1,e.1.2),d.2+e.2)
  | _,_,c => (([],c),0)

theorem measuredSub_spec (xs ys : List Bool) (h : xs.length=ys.length) (c : Bool) :
    measuredSub xs ys c=(subtract xs ys c,13*xs.length) := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [measuredSub,subtract]
  | cons a as ih => cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [measuredSub,subtract,countedCell_spec,ih _ h,Nat.mul_succ,Nat.add_comm]

def muxCell (s a b : Bool) : StateM ℕ Bool := do
  let t ← gate (!s); let u ← gate (s && a); let v ← gate (t && b); gate (u || v)

theorem muxCell_spec : ∀ s a b : Bool,(muxCell s a b).run 0 = (if s then a else b,4) := by intro s a b; cases s <;> cases a <;> cases b <;> rfl

def mux (s : Bool) : List Bool → List Bool → List Bool × ℕ
  | x::xs,y::ys =>
    let a := (muxCell s x y).run 0; let z := mux s xs ys
    (a.1::z.1,a.2+z.2)
  | _,_ => ([],0)

theorem mux_spec (b : Bool) (xs ys : List Bool) (h : xs.length=ys.length) :
    mux b xs ys=(if b then xs else ys,4*xs.length) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mux]
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp only [List.length_cons,Nat.succ.injEq] at h
                   cases b <;> simp [mux,muxCell_spec,ih _ h,Nat.mul_succ,Nat.add_comm]

/-- Read a width-w trial numerator, and either keep it or subtract d once.
The successful-comparison bit becomes the new quotient bit. -/
def conditional (w x d : ℕ) : (ℕ × Bool) × ℕ :=
  let u := bits w x; let v := bits w d
  let z := measuredSub u v false
  let m := mux z.1.2 u z.1.1
  let b := (gate (!z.1.2)).run 0
  ((value m.1,b.1),z.2+m.2+b.2)

theorem conditional_spec {w x d : ℕ} (hx : x<2^w) (hd : d<2^w) :
    conditional w x d = ((if x<d then x else x-d, decide (d≤x)),17*w+1) := by
  let u := bits w x; let v := bits w d
  have hlen : u.length=v.length := by simp [u,v,bits_length]
  have hl := subtract_length u v hlen false
  have h := subtract_spec u v hlen false
  have hv := value_lt (subtract u v false).1
  rw [hl] at hv
  have hux : value u=x := value_bits hx
  have hvd : value v=d := value_bits hd
  have hlu : u.length=w := bits_length ..
  rw [hlu] at hv
  rw [hux,hvd,hlu] at h
  dsimp only [conditional]
  rw [show bits w x=u from rfl,show bits w d=v from rfl,measuredSub_spec _ _ hlen false]
  simp only [mux_spec _ _ _ hl.symm,hlu]
  cases hb : (subtract u v false).2 <;> simp [hb] at h ⊢
  · have hh : d≤x := by omega
    have hm : value (subtract u v false).1=x-d := by omega
    simp [hh,not_lt.mpr hh,hm,gate,StateT.run]; omega
  · have hh : x<d := by omega
    simp [hh,not_le.mpr hh,hux,gate,StateT.run]; omega

end Patience.Orders.Binary
