module
public import Patience.OrdersBinarySign
public import Patience.OrdersBinaryWord

/-! # Physical fixed Hadamard-factor ROM input
Read every raw address bit into a finite 64-valued register modulo 64.
In-range order-2 and order-36 addresses are unchanged by this finite
decode. The final operation is one fixed finite truth-table lookup. -/
@[expose] public section
namespace Patience.Orders.Query.FixedFactorMachine

open Binary

inductive Tag | two | thirtySix deriving DecidableEq, Repr

def Tag.factor : Tag → Factor
  | .two => .two
  | .thirtySix => .thirtySix

instance : Finite Tag := Finite.of_injective
  (fun t : Tag => ((match t with | .two => 0 | .thirtySix => 1) : Fin 2))
  (by intro a b h; cases a <;> cases b <;> simp_all)

abbrev Register := ZMod 64

/-- This is a fixed function of a finite tag and two finite registers.
The out-of-range value is only a defensive ROM case. -/
def rom (tag : Tag) (x y : Register) : Bool :=
  if hx : x.val<size tag.factor then
    if hy : y.val<size tag.factor then factorBit tag.factor ⟨x.val,hx⟩ ⟨y.val,hy⟩ else true
  else true

inductive PC
  | left (acc weight : Register) | right (x acc weight : Register) | emit (b : Bool) | done
deriving DecidableEq, Repr

private def pcCode : PC → Fin 4 × Register × Register × Register × Bool
  | .left x p => (0,x,p,0,false)
  | .right x y p => (1,x,y,p,false)
  | .emit b => (2,0,0,0,b)
  | .done => (3,0,0,0,false)

instance : Finite PC := Finite.of_injective pcCode
  (by intro a b h; cases a <;> cases b <;> simp_all [pcCode,Prod.ext_iff])

structure Config where
  tag : Tag
  pc : PC
  left : List Bool
  right : List Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Tag × PC

def control (c : Config) : Control := ⟨c.tag,c.pc⟩

def step (c : Config) : Config :=
  match c.pc with
  | .left a p =>
    match c.left with
    | [] => {c with pc := .right a 0 1}
    | b::xs => {c with pc := .left (a+p*(b.toNat:ℕ)) (2*p), left := xs}
  | .right x a p =>
    match c.right with
    | [] => {c with pc := .emit (rom c.tag x a)}
    | b::ys => {c with pc := .right x (a+p*(b.toNat:ℕ)) (2*p), right := ys}
  | .emit b => {c with pc := .done, out := b::c.out}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (tag : Tag) (xs ys : List Bool) : Config := ⟨tag,.left 0 1,xs,ys,[]⟩

private theorem scan_value (b : Bool) (xs : List Bool) (a p : Register) :
    (a+p*(b.toNat:ℕ))+(2*p)*(value xs:ℕ)=a+p*(value (b::xs):ℕ) := by
  simp only [value,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem scan_left (tag : Tag) (xs ys : List Bool) (out : List Bool) (a p : Register) :
    run (xs.length+1) ⟨tag,.left a p,xs,ys,out⟩ =
      ⟨tag,.right (a+p*(value xs:ℕ)) 0 1,[],ys,out⟩ := by
  induction xs generalizing a p with
  | nil => simp [value,run,step]
  | cons x xs ih =>
    change run (xs.length+1) ⟨tag,.left (a+p*(x.toNat:ℕ)) (2*p),xs,ys,out⟩=_
    rw [ih,scan_value]

theorem scan_right (tag : Tag) (ys : List Bool) (out : List Bool) (x a p : Register) :
    run (ys.length+2) ⟨tag,.right x a p,[],ys,out⟩ =
      ⟨tag,.done,[],[],rom tag x (a+p*(value ys:ℕ))::out⟩ := by
  induction ys generalizing a p with
  | nil => simp [value,run,step]
  | cons y ys ih =>
    change run (ys.length+2) ⟨tag,.right x (a+p*(y.toNat:ℕ)) (2*p),[],ys,out⟩=_
    rw [ih,scan_value]

theorem tag_size (tag : Tag) : size tag.factor≤64 := by cases tag <;> decide

theorem rom_exact (tag : Tag) (i j : Fin (size tag.factor)) :
    rom tag (i.val:Register) (j.val:Register)=factorBit tag.factor i j := by
  have hi : ((i.val:Register)).val=i.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le (tag_size tag))]
  have hj : ((j.val:Register)).val=j.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (j.isLt.trans_le (tag_size tag))]
  simp only [rom,hi,hj,i.isLt,j.isLt,dite_true]

/-- Valid physical input through the exact fixed factor table, consuming
both bit stacks. The finite ROM output gives the actual source Boolean. -/
theorem fixed_input (tag : Tag) (w : ℕ) (i j : Fin (size tag.factor))
    (hi : i.val<2^w) (hj : j.val<2^w) :
    run (2*w+3) (start tag (bits w i.val) (bits w j.val)) =
      ⟨tag,.done,[],[],[factorBit tag.factor i j]⟩ := by
  let xs := bits w i.val
  let ys := bits w j.val
  have e₁ := scan_left tag xs ys [] 0 1
  have e₂ := scan_right tag ys [] (i.val:Register) 0 1
  simp only [xs,ys,bits_length,zero_add,one_mul,value_bits hi,value_bits hj,rom_exact] at e₁ e₂
  change run (2*w+3) ⟨tag,.left 0 1,xs,ys,[]⟩=_
  rw [show 2*w+3=(w+1)+(w+2) by omega,run_add,e₁,e₂]

end Patience.Orders.Query.FixedFactorMachine
