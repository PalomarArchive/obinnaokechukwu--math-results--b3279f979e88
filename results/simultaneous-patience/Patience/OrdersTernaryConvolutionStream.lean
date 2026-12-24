module
public import Patience.OrdersTernaryConvolutionMachine
public import Patience.OrdersTernaryIteratorWords

/-! # Canonical word to one convolution input stream

The externally supplied unary count is the number of coefficients, not
a built-in word index. Missing input is padded by zero, with the single
implicit leading one emitted at exhaustion for monic words. The machine
can return the selected prefix forward or backward. The selected prefix
of the original storage is consumed; callers needing the original word
again must save it or obtain a copy. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryConvolutionStream

inductive Control where
  | seek (monic forward : Bool)
  | read (monic forward : Bool)
  | save (monic forward : Bool) (x : K)
  | flip
  | place (x : K)
  | done
deriving DecidableEq, Repr

def controlCode : Control → Fin 6 × Bool × Bool × K
  | .seek m f => (0,m,f,0)
  | .read m f => (1,m,f,0)
  | .save m f x => (2,m,f,x)
  | .flip => (3,false,false,0)
  | .place x => (4,false,false,x)
  | .done => (5,false,false,0)

theorem controlCode_injective : Function.Injective controlCode := by
  intro s t h
  cases s <;> cases t <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  word : List K
  count : List Unit
  backward : List K
  forward : List K
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .seek m f =>
    match c.count with
    | [] => { c with pc := if f then .flip else .done }
    | _::cs => { c with pc := .read m f, count := cs }
  | .read m f =>
    match c.word with
    | x::xs => { c with pc := .save m f x, word := xs }
    | [] => { c with pc := .save false f (if m then 1 else 0) }
  | .save m f x => { c with pc := .seek m f, backward := x::c.backward }
  | .flip =>
    match c.backward with
    | [] => { c with pc := .done }
    | x::xs => { c with pc := .place x, backward := xs }
  | .place x => { c with pc := .flip, forward := x::c.forward }
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (monic forward : Bool) (word : List K) (count : List Unit) : Config :=
  ⟨.seek monic forward,word,count,[],[]⟩

/-- Mathematical coefficient value on the immutable input word encoding. -/
def coefficient (m : Bool) (xs : List K) (i : ℕ) : K :=
  (xs[i]?).getD (if m && i==xs.length then 1 else 0)

theorem coefficient_cons_zero (m : Bool) (x : K) (xs : List K) :
    coefficient m (x::xs) 0=x := rfl

theorem coefficient_cons_succ (m : Bool) (x : K) (xs : List K) (i : ℕ) :
    coefficient m (x::xs) (i+1)=coefficient m xs i := by
  simp [coefficient]

theorem coefficient_nil_zero (m : Bool) : coefficient m [] 0=(if m then 1 else 0) := by
  cases m <;> rfl

theorem coefficient_nil_succ (m : Bool) (i : ℕ) :
    coefficient m [] (i+1)=coefficient false [] i := by simp [coefficient]

def selected (m : Bool) (xs : List K) (n : ℕ) : List K :=
  List.ofFn (fun i : Fin n => coefficient m xs i)

theorem selected_cons (m : Bool) (x : K) (xs : List K) (n : ℕ) :
    selected m (x::xs) (n+1)=x::selected m xs n := by
  simp only [selected,List.ofFn_succ,Fin.val_zero,Fin.val_succ,coefficient_cons_zero,
    coefficient_cons_succ]

theorem selected_nil (m : Bool) (n : ℕ) :
    selected m [] (n+1)=(if m then 1 else 0)::selected false [] n := by
  simp only [selected,List.ofFn_succ,Fin.val_zero,Fin.val_succ,coefficient_nil_zero,
    coefficient_nil_succ]

theorem collect (n : ℕ) (m f : Bool) (xs ys out : List K) :
    run (3*n) ⟨.seek m f,xs,List.replicate n (),ys,out⟩ =
      ⟨.seek (m && decide (n≤xs.length)) f,xs.drop n,[],(selected m xs n).reverse++ys,out⟩ := by
  induction n generalizing m xs ys with
  | zero => simp [run,selected]
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,run_add]
    cases xs with
    | nil =>
      change run (3*n) ⟨.seek false f,[],List.replicate n (), (if m then 1 else 0)::ys,out⟩ = _
      rw [ih,selected_nil]
      simp [List.reverse_cons,List.append_assoc]
    | cons x xs =>
      change run (3*n) ⟨.seek m f,xs,List.replicate n (),x::ys,out⟩ = _
      rw [ih,selected_cons]
      simp [List.reverse_cons,List.append_assoc]

theorem flip_run (xs ys word : List K) :
    run (2*xs.length+1) ⟨.flip,word,[],xs,ys⟩ =
      ⟨.done,word,[],[],xs.reverse++ys⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.flip,word,[],xs,x::ys⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem backward_run (m : Bool) (xs : List K) (n : ℕ) :
    run (3*n+1) (start m false xs (List.replicate n ())) =
      ⟨.done,xs.drop n,[],(selected m xs n).reverse,[]⟩ := by
  rw [run_add,start,collect]
  simp [run,step]

theorem forward_run (m : Bool) (xs : List K) (n : ℕ) :
    run (5*n+2) (start m true xs (List.replicate n ())) =
      ⟨.done,xs.drop n,[],[],selected m xs n⟩ := by
  rw [show 5*n+2=3*n+(1+(2*n+1)) by omega,run_add,run_add,start,collect]
  simp only [List.append_nil]
  change run (2*n+1) ⟨.flip,xs.drop n,[],(selected m xs n).reverse,[]⟩ = _
  have len : ((selected m xs n).reverse).length=n := by simp [selected]
  have hf := flip_run (selected m xs n).reverse [] (xs.drop n)
  rw [len] at hf
  rw [hf]
  simp

theorem coefficient_word {a : ℕ} (w : Word a) (m : Bool) (i : ℕ) :
    coefficient m (TernaryIterator.encode w) i=if m then monicCoeff w i else lower w i := by
  by_cases h : i<a
  · have h' : i < (TernaryIterator.encode w).length := by simpa [TernaryIterator.encode] using h
    rw [coefficient,getElem?_pos (TernaryIterator.encode w) i h',TernaryIterator.encode_get w ⟨i,h⟩]
    cases m <;> simp [monicCoeff,lower,h,h.ne]
  · have h' : (TernaryIterator.encode w).length ≤ i := by
      simpa [TernaryIterator.encode] using Nat.le_of_not_lt h
    rw [coefficient,getElem?_neg (TernaryIterator.encode w) i (by omega)]
    cases m <;> simp [TernaryIterator.encode,monicCoeff,lower,h]

theorem selected_word {a : ℕ} (w : Word a) (m : Bool) (n : ℕ) :
    selected m (TernaryIterator.encode w) n =
      List.ofFn (fun i : Fin n => if m then monicCoeff w i else lower w i) := by
  simp only [selected,coefficient_word]

end Patience.Orders.FieldSearch.TernaryConvolutionStream
