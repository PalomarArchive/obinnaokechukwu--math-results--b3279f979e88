module
public import Patience.OrdersBinarySubtract

/-! # A finite-state bit-stack implementation of conditional subtraction
A stack operation reads/pops one top bit or pushes one bit. Instructions
read interleaved low-to-high operands, keep the original and difference
on two work stacks, and empty both work stacks in the output phase.
No machine register stores an integer. -/
@[expose] public section
namespace Patience.Orders.Binary.ConditionalMachine

inductive Control where
  | left (borrow : Bool)
  | right (borrow x : Bool)
  | remember (borrow x d : Bool)
  | subtract (borrow x d : Bool)
  | takeOriginal (borrow : Bool)
  | takeDifference (borrow x : Bool)
  | pushSelected (borrow bit : Bool)
  | emit (borrow : Bool)
  | done
  | malformed
deriving DecidableEq, Repr

def controlCode : Control → Fin 10 × Bool × Bool × Bool
  | .left b => (0,b,false,false)
  | .right b x => (1,b,x,false)
  | .remember b x d => (2,b,x,d)
  | .subtract b x d => (3,b,x,d)
  | .takeOriginal b => (4,b,false,false)
  | .takeDifference b x => (5,b,x,false)
  | .pushSelected b x => (6,b,x,false)
  | .emit b => (7,b,false,false)
  | .done => (8,false,false,false)
  | .malformed => (9,false,false,false)

theorem controlCode_injective : Function.Injective controlCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  input : List Bool
  original : List Bool
  difference : List Bool
  output : List Bool
deriving DecidableEq, Repr

/-- Every nonterminal transition performs at most one one-bit stack action.
The two terminal states stutter so bounded execution is total. -/
def step (c : Config) : Config :=
  match c.pc with
  | .left b =>
    match c.input with
    | [] => {c with pc := .takeOriginal b}
    | x::xs => {c with pc := .right b x, input := xs}
  | .right b x =>
    match c.input with
    | [] => {c with pc := .malformed}
    | d::ds => {c with pc := .remember b x d, input := ds}
  | .remember b x d =>
    {c with pc := .subtract b x d, original := x::c.original}
  | .subtract b x d =>
    let u := cell x d b
    {c with pc := .left u.2, difference := u.1::c.difference}
  | .takeOriginal b =>
    match c.original with
    | [] => {c with pc := .emit b}
    | x::xs => {c with pc := .takeDifference b x, original := xs}
  | .takeDifference b x =>
    match c.difference with
    | [] => {c with pc := .malformed}
    | d::ds => {c with pc := .pushSelected b (if b then x else d), difference := ds}
  | .pushSelected b x =>
    {c with pc := .takeOriginal b, output := x::c.output}
  | .emit b => {c with pc := .done, output := (!b)::c.output}
  | .done | .malformed => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

/-- Two bits per column, starting at the least significant column. -/
def interleave : List Bool → List Bool → List Bool
  | x::xs,d::ds => x::d::interleave xs ds
  | _,_ => []

theorem interleave_length (xs ds : List Bool) (h : xs.length=ds.length) :
    (interleave xs ds).length=2*xs.length := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp_all [interleave]
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [interleave,ih ds h]
      omega

theorem forward (xs ds : List Bool) (h : xs.length=ds.length) (b : Bool)
    (a s out : List Bool) :
    run (4*xs.length+1) ⟨.left b,interleave xs ds,a,s,out⟩ =
      let z := Binary.subtract xs ds b
      ⟨.takeOriginal z.2,[],xs.reverse++a,z.1.reverse++s,out⟩ := by
  induction xs generalizing ds b a s with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => simp at h
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 4*(xs.length+1)+1=4+(4*xs.length+1) by omega,run_add]
      change run (4*xs.length+1)
        ⟨.left (cell x d b).2,interleave xs ds,x::a,(cell x d b).1::s,out⟩=_
      rw [ih ds h]
      simp [Binary.subtract,List.reverse_cons,List.append_assoc]

theorem backward (xs ds : List Bool) (h : xs.length=ds.length) (b : Bool)
    (out : List Bool) :
    run (3*xs.length+2) ⟨.takeOriginal b,[],xs,ds,out⟩ =
      ⟨.done,[],[],[],(!b)::(if b then xs.reverse else ds.reverse)++out⟩ := by
  induction xs generalizing ds out with
  | nil =>
    cases ds with
    | nil => cases b <;> rfl
    | cons d ds => simp at h
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 3*(xs.length+1)+2=3+(3*xs.length+2) by omega,run_add]
      change run (3*xs.length+2)
        ⟨.takeOriginal b,[],xs,ds,(if b then x else d)::out⟩=_
      rw [ih ds h]
      cases b <;> simp [List.reverse_cons,List.append_assoc]

def start (input : List Bool) : Config := ⟨.left false,input,[],[],[]⟩

/-- The stated transition schedule empties all input and working stacks. -/
theorem encoded_correct (xs ds : List Bool) (h : xs.length=ds.length) :
    run (7*xs.length+3) (start (interleave xs ds)) =
      let z := Binary.subtract xs ds false
      ⟨.done,[],[],[],(!z.2)::(if z.2 then xs else z.1)⟩ := by
  let z := Binary.subtract xs ds false
  have hl : z.1.length=xs.length := subtract_length xs ds h false
  have hr : xs.reverse.length=z.1.reverse.length := by simp [hl]
  rw [show 7*xs.length+3=(4*xs.length+1)+(3*xs.length+2) by omega,run_add]
  unfold start
  rw [forward xs ds h]
  change run (3*xs.length+2) ⟨.takeOriginal z.2,[],xs.reverse++[],z.1.reverse++[],[]⟩=_
  simp only [List.append_nil]
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    (backward xs.reverse z.1.reverse hr z.2 [])

def readOutput : List Bool → ℕ × Bool
  | [] => (0,false)
  | b::xs => (value xs,b)

/-- Exact existing conditional on two width-w operands. The returned
arithmetic gate count is distinct from the machine's transitions. -/
theorem conditional_correct (w x d : ℕ) :
    let result := run (7*w+3) (start (interleave (bits w x) (bits w d)))
    result.pc=.done ∧ result.input=[] ∧ result.original=[] ∧ result.difference=[] ∧
      readOutput result.output=(conditional w x d).1 := by
  intro result
  let xs := bits w x
  let ds := bits w d
  have hh : xs.length=ds.length := by simp [xs,ds,bits_length]
  have hw : xs.length=w := bits_length _ _
  have hz := encoded_correct xs ds hh
  rw [hw] at hz
  change result=_ at hz
  rw [hz]
  dsimp [readOutput,conditional]
  rw [show bits w x=xs from rfl,show bits w d=ds from rfl,measuredSub_spec _ _ hh false]
  have hl := subtract_length xs ds hh false
  rw [mux_spec _ _ _ hl.symm]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem value_word_inj {xs ys : List Bool} (hl : xs.length=ys.length) (hv : value xs=value ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases x <;> cases y <;> simp [value] at hv ⊢ <;> first
        | exact ih hl (by omega)
        | omega

/-- Binary I/O version: on 2w input bits, at most 7w+3 transitions
leave exactly w+1 output bits: the success flag and the selected word. -/
theorem io_correct (w x d : ℕ) (hx : x<2^w) (hd : d<2^w) :
    let input := interleave (bits w x) (bits w d)
    let selected := if x<d then x else x-d
    input.length=2*w ∧
      run (7*w+3) (start input)=⟨.done,[],[],[],decide (d≤x)::bits w selected⟩ := by
  intro input selected
  let xs := bits w x
  let ds := bits w d
  have hw : xs.length=w := bits_length _ _
  have hh : xs.length=ds.length := by simp [xs,ds,bits_length]
  have hlen := (interleave_length xs ds hh).trans (congrArg (2*·) hw)
  let z := Binary.subtract xs ds false
  let chosen := if z.2 then xs else z.1
  have he : run (7*w+3) (start input)=⟨.done,[],[],[],(!z.2)::chosen⟩ := by
    simpa only [hw] using encoded_correct xs ds hh
  have hout := (conditional_correct w x d).2.2.2.2
  change readOutput (run (7*w+3) (start input)).output=(conditional w x d).1 at hout
  rw [he,conditional_spec hx hd] at hout
  have ho : (value chosen,!z.2)=(selected,decide (d≤x)) := hout
  have hv : value chosen=selected := congrArg (fun t : ℕ×Bool => t.1) ho
  have hflag : (!z.2)=decide (d≤x) := congrArg (fun t : ℕ×Bool => t.2) ho
  have hc : chosen.length=w := by
    unfold chosen
    split
    · exact hw
    · exact (subtract_length xs ds hh false).trans hw
  have hs : selected<2^w := by
    unfold selected
    split
    · exact hx
    · exact (Nat.sub_le _ _).trans_lt hx
  have hbits : chosen=bits w selected :=
    value_word_inj (hc.trans (bits_length _ _).symm) (hv.trans (value_bits hs).symm)
  exact ⟨hlen,by rw [he,hflag,hbits]⟩

end Patience.Orders.Binary.ConditionalMachine
