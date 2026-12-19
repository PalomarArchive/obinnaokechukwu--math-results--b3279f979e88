module

public import WienerOrientations.Emitter
public import WienerOrientations.Checker

@[expose] public section

/-! Finite deterministic word programs with composition and bounded repetition.
A tape carries a dimension and finitely specified tables. Every read outside
a matrix or vector is zero; scalar fields ignore the supplied addresses. -/
namespace WienerOrientations.Word
set_option autoImplicit false

structure Tape where
  n : ℕ
  mem : Mem

def Tape.matrix (n t : ℕ) (a : Fin n → Fin n → ℕ) : Tape :=
  ⟨n, fun b i j => match b with
    | 0 => t
    | 1 => if hi : i < n then if hj : j < n then a ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
    | _+2 => 0⟩

def Tape.rows (m n t : ℕ) (l r : Fin m → ℕ) : Tape :=
  ⟨m, fun b i _ => match b with
    | 0 => n
    | 1 => t
    | 2 => if hi : i < m then l ⟨i,hi⟩ else 0
    | 3 => if hi : i < m then r ⟨i,hi⟩ else 0
    | _+4 => 0⟩

def Tape.read (x : Tape) (e : Expr) : ℕ := eval x.n x.mem (fun _ => 0) e

inductive Cmd where
  | skip
  | matrix (dim head adj : Expr)
  | rows (dim head threshold left right : Expr)
  | put (bank i j value : Expr)
  | seq (p q : Cmd)
  | repeatN (count : Expr) (p : Cmd)

def Cmd.run (x : Tape) : Cmd → Tape
  | .skip => x
  | .matrix dim head adj =>
    Tape.matrix (x.read dim) (x.read head)
      (fun i j => eval x.n x.mem (Emitter.registers i.val j.val) adj)
  | .rows dim head t l r =>
    Tape.rows (x.read dim) (x.read head) (x.read t)
      (fun i => eval x.n x.mem (Emitter.registers i.val 0) l)
      (fun i => eval x.n x.mem (Emitter.registers i.val 0) r)
  | .put b i j v => ⟨x.n,fun a c d =>
      if a = x.read b ∧ c = x.read i ∧ d = x.read j then x.read v else x.mem a c d⟩
  | .seq p q => q.run (p.run x)
  | .repeatN count p => (fun y => p.run y)^[x.read count] x

/-- The three guess fields are independent: one trit per row, one bit
and one word at most n per cell. The first two banks are left untouched.
The preparatory program may pad the tape before this choice. -/
structure Guess (n : ℕ) where
  trit : Fin n → Fin 3
  bit : Fin n → Fin n → Bool
  index : Fin n → Fin n → Fin (n+1)

def Tape.extend (x : Tape) (w : Guess x.n) : Tape :=
  ⟨x.n,fun b i j => match b with
    | 0 => x.mem 0 i j
    | 1 => x.mem 1 i j
    | 2 => if hi : i < x.n then if j = 0 then (w.trit ⟨i,hi⟩).val else 0 else 0
    | 3 => if hi : i < x.n then if hj : j < x.n then
        if w.bit ⟨i,hi⟩ ⟨j,hj⟩ then 1 else 0 else 0 else 0
    | 4 => if hi : i < x.n then if hj : j < x.n then
        (w.index ⟨i,hi⟩ ⟨j,hj⟩).val else 0 else 0
    | _+5 => 0⟩


structure Problem where
  Input : Type
  tape : Input → Tape
  size : Input → ℕ
  yes : Input → Prop

structure CutInput where
  n : ℕ
  m : ℕ
  H : SimpleGraph (Fin n)
  e : EdgeNames H (Fin m)
  k : Fin (m+1)

def cutProblem : Problem where
  Input := CutInput
  tape c := ⟨c.m, Emitter.input c.e c.k⟩
  size c := c.n + c.m
  yes c := c.k.val ≤ maxCut c.e

structure GraphInput where
  n : ℕ
  G : SimpleGraph (Fin n)
  dec : DecidableRel G.Adj
  t : ℕ

def graphTape (x : GraphInput) : Tape :=
  letI := x.dec
  Tape.matrix x.n (min x.t (x.n^3)) (fun i j => if x.G.Adj i j then 1 else 0)

def wienerProblem (g : ℕ) : Problem where
  Input := GraphInput
  tape := graphTape
  size x := x.n
  yes x := x.G.Colorable 3 ∧ (g : ℕ∞) ≤ x.G.egirth ∧ minimum x.G ≤ x.t


def checked (x : Tape) (K : ℕ) (e : Expr) : Prop :=
  Safe x.n x.mem (fun _ => 0) K e

/-- K bounds both primitive word instructions and integer magnitudes.
The table constructors pay for every evaluation and every output cell.
A repetition runs the same finite program in the successive states. -/
def Cmd.Within (K : ℕ) (x : Tape) : Cmd → Prop
  | .skip => 1 ≤ K
  | .matrix d h a =>
      8 + cost x.n d + cost x.n h + x.read d * x.read d * (cost x.n a + 8) ≤ K ∧
      checked x K d ∧ checked x K h ∧
      ∀ i j : Fin (x.read d), Safe x.n x.mem (Emitter.registers i.val j.val) K a
  | .rows d h t l r =>
      8 + cost x.n d + cost x.n h + cost x.n t +
        x.read d * (cost x.n l + cost x.n r + 8) ≤ K ∧
      checked x K d ∧ checked x K h ∧ checked x K t ∧
      ∀ i : Fin (x.read d), Safe x.n x.mem (Emitter.registers i.val 0) K l ∧
        Safe x.n x.mem (Emitter.registers i.val 0) K r
  | .put b i j v => 1 + cost x.n b + cost x.n i + cost x.n j + cost x.n v ≤ K ∧
      checked x K b ∧ checked x K i ∧ checked x K j ∧ checked x K v
  | .seq p q => ∃ i j, i+j ≤ K ∧ p.Within i x ∧ q.Within j (p.run x)
  | .repeatN e p => checked x K e ∧ ∃ k : ℕ,
      2 + cost x.n e + x.read e * (k+4) ≤ K ∧
      ∀ i : Fin (x.read e), p.Within k ((fun y => p.run y)^[i.val] x)

/-- Preparation, guessing and checking have one common polynomial bound,
hence their sum has a polynomial bound. Every guess is checked within budget. -/
def InNP (P : Problem) : Prop :=
  ∃ (prepare verify : Cmd) (test : Expr) (p : Budget), ∀ a : P.Input,
    let x := P.tape a
    let y := prepare.run x
    let K := p.atSize (P.size a)
    prepare.Within K x ∧ y.n + 2 ≤ K ∧ y.n * (2*y.n+1) ≤ K ∧
    (∀ w : Guess y.n, let z := y.extend w
      verify.Within K z ∧ cost (verify.run z).n test ≤ K ∧ checked (verify.run z) K test) ∧
    (P.yes a ↔ ∃ w : Guess y.n, (verify.run (y.extend w)).read test = 1)

def Reduces (P Q : Problem) : Prop :=
  ∃ (f : P.Input → Q.Input) (program : Cmd) (p : Budget), ∀ a : P.Input,
    (P.yes a ↔ Q.yes (f a)) ∧ program.run (P.tape a) = Q.tape (f a) ∧
    program.Within (p.atSize (P.size a)) (P.tape a) ∧ Q.size (f a) ≤ p.atSize (P.size a)

def binary (L : List Bool → Prop) : Problem where
  Input := List Bool
  tape l := Tape.matrix l.length 0 (fun i j =>
    if j.val = 0 ∧ l.get i = true then 1 else 0)
  size := List.length
  yes := L

def Hard (Q : Problem) : Prop :=
  ∀ L : List Bool → Prop, InNP (binary L) → Reduces (binary L) Q

def Complete (Q : Problem) : Prop := InNP Q ∧ Hard Q


def Budget.comp (p q : Budget) : Budget :=
  match p with
  | .size => q
  | .const c => .const c
  | .add x y => .add (x.comp q) (y.comp q)
  | .mul x y => .mul (x.comp q) (y.comp q)

theorem Budget.comp_bound (p q : Budget) {x y : ℕ} (h : x ≤ q.atSize y) :
    p.atSize x ≤ (p.comp q).atSize y := by
  induction p with
  | const c => simp [comp, atSize]
  | size => simpa [comp, atSize] using h
  | add p r ip ir =>
    simp only [comp, atSize]
    exact Nat.add_le_add ip ir
  | mul p r ip ir =>
    simp only [comp, atSize]
    exact Nat.mul_le_mul ip ir

theorem matrix_cost (D H A : Expr) (b : Budget) :
    ∃ p : Budget, ∀ (B : ℕ) (x : Tape),
    x.n ≤ b.atSize B → Fits x.mem (fun _ => 0) (b.atSize B) →
    x.read D ≤ b.atSize B →
    Cmd.Within (p.atSize B) x (.matrix D H A) ∧ x.read D ≤ p.atSize B := by
  let p := Budget.add
    (.add (.add (.add (.const 8) (D.budget b)) (H.budget b))
      (.mul (.mul b b) (.add (A.budget b) (.const 8))))
    (.add (A.budget b) b)
  refine ⟨p,?_⟩
  intro B x hn h hd
  obtain ⟨hdc,hds⟩ := bounded D b hn h
  obtain ⟨hhc,hhs⟩ := bounded H b hn h
  obtain ⟨hac,_⟩ := bounded A b hn h
  simp only [Cmd.Within,p,Budget.atSize,checked]
  have htotal := Nat.mul_le_mul (Nat.mul_le_mul hd hd) (Nat.add_le_add_right hac 8)
  refine ⟨⟨by omega,hds _ (by omega),hhs _ (by omega),?_⟩, by omega⟩
  intro i j
  have hf : Fits x.mem (Emitter.registers i.val j.val) (b.atSize B) := by
    refine ⟨h.1,?_⟩
    rintro (_|_|k)
    · exact i.isLt.le.trans hd
    · exact j.isLt.le.trans hd
    · exact Nat.zero_le _
  exact (bounded A b hn hf).2 _ (by omega)

theorem direct (P : Problem) (e : Expr) (b : Budget)
    (fit : ∀ a : P.Input, let x := P.tape a
      x.n ≤ b.atSize (P.size a) ∧
      ∀ w : Guess x.n, Fits (x.extend w).mem (fun _ => 0) (b.atSize (P.size a)))
    (eq : ∀ a : P.Input, let x := P.tape a
      P.yes a ↔ ∃ w : Guess x.n, (x.extend w).read e = 1) :
    InNP P := by
  let p := Budget.add (e.budget b) (.add (.add b (.const 2)) (.mul b (.add (.mul (.const 2) b) (.const 1))))
  refine ⟨.skip,.skip,e,p,?_⟩
  intro a
  let x := P.tape a
  have hn : x.n ≤ b.atSize (P.size a) := (fit a).1
  have hw := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
  change Cmd.Within (p.atSize (P.size a)) x .skip ∧
    x.n+2 ≤ p.atSize (P.size a) ∧ x.n*(2*x.n+1) ≤ p.atSize (P.size a) ∧
    (∀ w : Guess x.n, Cmd.Within (p.atSize (P.size a)) (x.extend w) .skip ∧
      cost x.n e ≤ p.atSize (P.size a) ∧ checked (x.extend w) (p.atSize (P.size a)) e) ∧ _
  simp only [Cmd.Within,p,Budget.atSize]
  refine ⟨by omega,by omega,by omega,?_,eq a⟩
  intro w
  obtain ⟨hc,hs⟩ := bounded e b hn ((fit a).2 w)
  exact ⟨by omega, by omega,hs _ (by omega)⟩

theorem Reduces.trans {P Q R : Problem} (h : Reduces P Q) (k : Reduces Q R) :
    Reduces P R := by
  obtain ⟨f,F,p,hf⟩ := h
  obtain ⟨g,G,q,hg⟩ := k
  refine ⟨g ∘ f, .seq F G, .add p (q.comp p),?_⟩
  intro a
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf a
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hg (f a)
  have hsize := Budget.comp_bound q p h₄
  simp only [Function.comp_apply,Cmd.run,Cmd.Within,Budget.atSize,h₂]
  exact ⟨h₁.trans k₁, k₂, ⟨_,_, Nat.add_le_add_left hsize _, h₃, k₃⟩, by omega⟩

end WienerOrientations.Word
