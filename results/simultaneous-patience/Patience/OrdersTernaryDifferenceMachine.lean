module
public import Patience.OrdersTernaryIteratorWords
public import Patience.OrdersBinaryField

/-! # The existing coefficientwise difference on physical ternary stacks
Operands are low-coefficient-first. Each pair is processed by the same
finite rail circuit as Gates.difference. Their original symbols and the
new symbol are physically restacked so both operand stacks are preserved. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryDifferenceMachine

/-- The actual source uses a rail swap to negate y before the add circuit. -/
def pointDifference (x y : K) : K :=
  Gates.decode (Gates.run Gates.add x (Gates.decode (Gates.encode y).swap))

theorem pointDifference_eq (x y : K) : pointDifference x y=x-y := by
  simp [pointDifference,Gates.neg_rails,Gates.add_correct,Gates.decode_encode,sub_eq_add_neg]

inductive Control where
  | readLeft
  | readRight (x : K)
  | saveLeft (x y : K)
  | saveRight (x y : K)
  | saveDifference (x y : K)
  | checkRightEnd
  | backLeft
  | putLeft (x : K)
  | backRight
  | putRight (x : K)
  | backDifference
  | putDifference (x : K)
  | done
  | malformed
deriving DecidableEq, Repr

def controlCode : Control → Fin 14 × K × K
  | .readLeft => (0,0,0)
  | .readRight x => (1,x,0)
  | .saveLeft x y => (2,x,y)
  | .saveRight x y => (3,x,y)
  | .saveDifference x y => (4,x,y)
  | .checkRightEnd => (5,0,0)
  | .backLeft => (6,0,0)
  | .putLeft x => (7,x,0)
  | .backRight => (8,0,0)
  | .putRight x => (9,x,0)
  | .backDifference => (10,0,0)
  | .putDifference x => (11,x,0)
  | .done => (12,0,0)
  | .malformed => (13,0,0)

theorem controlCode_injective : Function.Injective controlCode := by
  intro a b he
  cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  left : List K
  right : List K
  saveL : List K
  saveR : List K
  saveD : List K
  output : List K
deriving DecidableEq, Repr

/-- Every transition accesses at most one top symbol or pushes one symbol.
The only computation on symbols is the fixed, finite source rail circuit. -/
def step (c : Config) : Config :=
  match c.pc with
  | .readLeft =>
    match c.left with
    | [] => {c with pc := .checkRightEnd}
    | x::xs => {c with pc := .readRight x, left := xs}
  | .readRight x =>
    match c.right with
    | [] => {c with pc := .malformed}
    | y::ys => {c with pc := .saveLeft x y, right := ys}
  | .saveLeft x y => {c with pc := .saveRight x y, saveL := x::c.saveL}
  | .saveRight x y => {c with pc := .saveDifference x y, saveR := y::c.saveR}
  | .saveDifference x y => {c with pc := .readLeft, saveD := pointDifference x y::c.saveD}
  | .checkRightEnd =>
    match c.right with
    | [] => {c with pc := .backLeft}
    | _::_ => {c with pc := .malformed}
  | .backLeft =>
    match c.saveL with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .putLeft x, saveL := xs}
  | .putLeft x => {c with pc := .backRight, left := x::c.left}
  | .backRight =>
    match c.saveR with
    | [] => {c with pc := .malformed}
    | x::xs => {c with pc := .putRight x, saveR := xs}
  | .putRight x => {c with pc := .backDifference, right := x::c.right}
  | .backDifference =>
    match c.saveD with
    | [] => {c with pc := .malformed}
    | x::xs => {c with pc := .putDifference x, saveD := xs}
  | .putDifference x => {c with pc := .backLeft, output := x::c.output}
  | .done | .malformed => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (xs ys : List K) : Config := ⟨.readLeft,xs,ys,[],[],[],[]⟩

theorem collect (xs ys : List K) (h : xs.length=ys.length) (sx sy sd out : List K) :
    run (5*xs.length+2) ⟨.readLeft,xs,ys,sx,sy,sd,out⟩ =
      ⟨.backLeft,[],[],xs.reverse++sx,ys.reverse++sy,(List.zipWith pointDifference xs ys).reverse++sd,out⟩ := by
  induction xs generalizing ys sx sy sd with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 5*(xs.length+1)+2=5+(5*xs.length+2) by omega,run_add]
      change run (5*xs.length+2) ⟨.readLeft,xs,ys,x::sx,y::sy,pointDifference x y::sd,out⟩=_
      rw [ih ys h]
      simp [List.reverse_cons,List.append_assoc]

theorem restore (xs ys zs : List K) (hy : xs.length=ys.length) (hz : xs.length=zs.length)
    (l r out : List K) :
    run (6*xs.length+1) ⟨.backLeft,l,r,xs,ys,zs,out⟩ =
      ⟨.done,xs.reverse++l,ys.reverse++r,[],[],[],zs.reverse++out⟩ := by
  induction xs generalizing ys zs l r out with
  | nil =>
    cases ys <;> cases zs <;> simp_all [run,step]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases zs with
      | nil => simp at hz
      | cons z zs =>
        simp only [List.length_cons,Nat.succ.injEq] at hy hz
        rw [List.length_cons,show 6*(xs.length+1)+1=6+(6*xs.length+1) by omega,run_add]
        change run (6*xs.length+1) ⟨.backLeft,x::l,y::r,xs,ys,zs,z::out⟩=_
        rw [ih ys zs hy hz]
        simp [List.reverse_cons,List.append_assoc]

/-- Three symbols are collected and physically moved back for each pair. -/
theorem encoded_correct (xs ys : List K) (h : xs.length=ys.length) :
    run (11*xs.length+3) (start xs ys) =
      ⟨.done,xs,ys,[],[],[],List.zipWith pointDifference xs ys⟩ := by
  let z := List.zipWith pointDifference xs ys
  have hy : xs.reverse.length=ys.reverse.length := by simpa using h
  have hz : xs.reverse.length=z.reverse.length := by simp [z,h]
  rw [show 11*xs.length+3=(5*xs.length+2)+(6*xs.length+1) by omega,run_add]
  unfold start
  rw [collect xs ys h]
  change run (6*xs.length+1) ⟨.backLeft,[],[],xs.reverse++[],ys.reverse++[],z.reverse++[],[]⟩=_
  simpa only [List.append_nil,List.length_reverse,List.reverse_reverse] using
    restore xs.reverse ys.reverse z.reverse hy hz [] [] []

theorem encode_difference {a : ℕ} (u v : Word a) :
    TernaryIterator.encode (Gates.difference u v) =
      List.zipWith pointDifference (TernaryIterator.encode u) (TernaryIterator.encode v) := by
  apply List.ext_getElem
  · simp [TernaryIterator.encode_length]
  · intro i hu hv
    rw [List.getElem_zipWith]
    have hi : i<a := by simpa only [TernaryIterator.encode_length] using hu
    have hx := TernaryIterator.encode_get u ⟨i,hi⟩
    have hy := TernaryIterator.encode_get v ⟨i,hi⟩
    have hz := TernaryIterator.encode_get (Gates.difference u v) ⟨i,hi⟩
    rw [hx,hy,hz]
    simp [Gates.difference,pointDifference]

/-- The actual three-symbol physical machine realizes the original
Gates.difference and leaves the original operands unchanged. -/
theorem difference_run {a : ℕ} (u v : Word a) :
    run (11*a+3) (start (TernaryIterator.encode u) (TernaryIterator.encode v)) =
      ⟨.done,TernaryIterator.encode u,TernaryIterator.encode v,[],[],[],
       TernaryIterator.encode (Gates.difference u v)⟩ := by
  have he := encoded_correct (TernaryIterator.encode u) (TernaryIterator.encode v)
    (by simp [TernaryIterator.encode_length])
  simpa only [TernaryIterator.encode_length,←encode_difference] using he

end Patience.Orders.FieldSearch.TernaryDifferenceMachine
