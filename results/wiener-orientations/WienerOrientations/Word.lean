module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Uniform bounded-loop word programs. Each source term is a finite tree,
independent of both the input order and its contents. Read-only two-index banks
hold natural words. An iteration binds its counter in slot zero, shifting all
other registers one place. A Boolean word is true precisely at one. -/
namespace WienerOrientations.Word
set_option autoImplicit false

abbrev Mem := ℕ → ℕ → ℕ → ℕ
abbrev Regs := ℕ → ℕ

def push (i : ℕ) (r : Regs) : Regs
  | 0 => i
  | j+1 => r j

inductive Bin where
  | add | sub | mul | div | mod | eq | lt | le | conj | disj | imp | equiv

inductive Fold where
  | all | any | sum

inductive Expr where
  | lit (a : ℕ)
  | len
  | reg (i : ℕ)
  | get (bank : ℕ) (x y : Expr)
  | op (b : Bin) (x y : Expr)
  | loop (f : Fold) (body : Expr)

def Bin.apply (x y : ℕ) : Bin → ℕ
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .conj => if x = 1 ∧ y = 1 then 1 else 0
  | .disj => if x = 1 ∨ y = 1 then 1 else 0
  | .imp => if x = 1 → y = 1 then 1 else 0
  | .equiv => if x = 1 ↔ y = 1 then 1 else 0

def Fold.apply {n : ℕ} (a : Fin n → ℕ) : Fold → ℕ
  | .all => if ∀ i, a i = 1 then 1 else 0
  | .any => if ∃ i, a i = 1 then 1 else 0
  | .sum => ∑ i, a i

def eval (n : ℕ) (m : Mem) (r : Regs) : Expr → ℕ
  | .lit a => a
  | .len => n
  | .reg i => r i
  | .get b x y => m b (eval n m r x) (eval n m r y)
  | .op b x y => Bin.apply (eval n m r x) (eval n m r y) b
  | .loop f e => Fold.apply (fun i : Fin n => eval n m (push i.val r) e) f

/-- Strict evaluation, counting both children even for Boolean expressions.
A loop initializes its accumulator, invokes the body n times, and charges
counter updates, tests and folding. Table reads consume both address terms. -/
def cost (n : ℕ) : Expr → ℕ
  | .lit _ | .len | .reg _ => 1
  | .get _ x y | .op _ x y => cost n x + cost n y + 1
  | .loop _ e => 2 + n * (cost n e + 4)

def Fits (m : Mem) (r : Regs) (B : ℕ) : Prop :=
  (∀ b i j, m b i j ≤ B) ∧ (∀ i, r i ≤ B)

/-- Record a bound on every intermediate value, including address words and the
output. For a sum the partial accumulators are ≤ the final sum; Boolean folds
use just zero and one. -/
def Safe (n : ℕ) (m : Mem) (r : Regs) (K : ℕ) : Expr → Prop
  | .lit a => a ≤ K
  | .len => n ≤ K
  | .reg i => r i ≤ K
  | .get b x y => Safe n m r K x ∧ Safe n m r K y ∧ eval n m r (.get b x y) ≤ K
  | .op b x y => Safe n m r K x ∧ Safe n m r K y ∧ eval n m r (.op b x y) ≤ K
  | .loop f e => (∀ i : Fin n, Safe n m (push i.val r) K e) ∧
      eval n m r (.loop f e) ≤ K

/-- A nonnegative polynomial in an external size parameter. -/
inductive Budget where
  | const (c : ℕ)
  | size
  | add (p q : Budget)
  | mul (p q : Budget)

def Budget.atSize (B : ℕ) : Budget → ℕ
  | .const c => c
  | .size => B
  | .add p q => p.atSize B + q.atSize B
  | .mul p q => p.atSize B * q.atSize B

/-- The same program can be used when the input words themselves are bounded
by a polynomial in the physical input size. -/
def Expr.budget (b : Budget) : Expr → Budget
  | .lit c => .const (c+1)
  | .len | .reg _ => .add b (.const 1)
  | .get _ x y => .add (.add b (.const 1)) (.add (x.budget b) (y.budget b))
  | .op _ x y =>
    .add (.const 1) (.add (.add (x.budget b) (y.budget b)) (.mul (x.budget b) (y.budget b)))
  | .loop _ x => .add (.const 2) (.mul b (.add (x.budget b) (.const 4)))

variable {n B K : ℕ} {m : Mem} {r : Regs}

theorem Budget.polynomial (p : Budget) : ∃ k : ℕ, ∀ B : ℕ, p.atSize B ≤ (B+2)^k := by
  induction p with
  | const c =>
    refine ⟨c, ?_⟩
    intro B
    rw [atSize]
    have h : c+1 ≤ (B+2)^c := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ, Nat.mul_add, Nat.mul_two]
        omega
    omega
  | size => exact ⟨1,fun B => by rw [atSize,pow_one]; omega⟩
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨max a b + 1,?_⟩
    intro B
    have h : p.atSize B ≤ (B + 2)^(max a b) :=
      (ha B).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have h' : q.atSize B ≤ (B + 2)^(max a b) :=
      (hb B).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    rw [atSize, pow_succ, Nat.mul_add,Nat.mul_two]
    omega
  | mul p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨a+b,?_⟩
    intro B
    rw [atSize,pow_add]
    exact Nat.mul_le_mul (ha B) (hb B)

theorem Safe.result {e : Expr} (h : Safe n m r K e) : eval n m r e ≤ K := by
  cases e with
  | lit _ | reg _ | len => simpa [Safe,eval] using h
  | get _ _ _ | op _ _ _ => rw [Safe] at h; exact h.2.2
  | loop _ _ => rw [Safe] at h; exact h.2

private theorem bin_bound (b : Bin) (x y : ℕ) :
    Bin.apply x y b ≤ 1 + (x+y+x*y) := by
  cases b <;> rw [Bin.apply]
  · omega
  · omega
  · omega
  · exact (Nat.div_le_self x y).trans (by omega)
  · exact (Nat.mod_le x y).trans (by omega)
  all_goals split <;> omega

private theorem fold_bound (f : Fold) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ K) :
    Fold.apply a f ≤ 1+n*K := by
  cases f <;> rw [Fold.apply]
  · split <;> omega
  · split <;> omega
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ha i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    change (∑ i, a i) ≤ n*K at h
    omega

theorem bounded (e : Expr) (b : Budget)
    (hn : n ≤ b.atSize B) (h : Fits m r (b.atSize B)) :
    cost n e ≤ (e.budget b).atSize B ∧
      ∀ k : ℕ, (e.budget b).atSize B ≤ k → Safe n m r k e := by
  induction e generalizing r with
  | lit a =>
    simp only [cost,Expr.budget,Budget.atSize,Safe]
    exact ⟨by omega,fun k hk => by omega⟩
  | len =>
    simp only [cost,Expr.budget,Budget.atSize,Safe]
    exact ⟨by omega,fun k hk => by omega⟩
  | reg a =>
    have := h.2 a
    simp only [cost,Expr.budget,Budget.atSize,Safe]
    exact ⟨by omega,fun k hk => by omega⟩
  | get j x y hx hy =>
    obtain ⟨hx',sx⟩ := hx h
    obtain ⟨hy',sy⟩ := hy h
    simp only [cost,Expr.budget,Budget.atSize,Safe,eval]
    refine ⟨by omega, fun k hk => ⟨sx k (by omega), sy k (by omega), ?_⟩⟩
    exact (h.1 _ _ _).trans (by omega)
  | op j x y hx hy =>
    obtain ⟨hx',sx⟩ := hx h
    obtain ⟨hy',sy⟩ := hy h
    simp only [cost,Expr.budget,Budget.atSize,Safe,eval]
    refine ⟨by omega, fun k hk => ⟨sx k (by omega), sy k (by omega), ?_⟩⟩
    have ax := (sx _ le_rfl).result
    have ay := (sy _ le_rfl).result
    apply (bin_bound _ _ _).trans
    exact le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add ax ay)
      (Nat.mul_le_mul ax ay)) _) hk
  | loop f e ih =>
    obtain ⟨he,_⟩ := ih h
    have hpush (i : Fin n) : Fits m (push i.val r) (b.atSize B) := by
      refine ⟨h.1,?_⟩
      rintro (_|j)
      · exact i.isLt.le.trans hn
      · exact h.2 j
    have hbody : (e.budget b).atSize B ≤ 2 + b.atSize B * ((e.budget b).atSize B + 4) ∨ n = 0 := by
      by_cases hzero : n = 0
      · exact .inr hzero
      have := Nat.mul_le_mul_right ((e.budget b).atSize B + 4) (show 1 ≤ b.atSize B by omega)
      left
      omega
    simp only [cost, Expr.budget, Budget.atSize, Safe, eval]
    refine ⟨Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.add_le_add_right he _)) _,?_⟩
    intro k hk
    refine ⟨fun i => (ih (hpush i)).2 k (by have := i.isLt; omega),?_⟩
    have hu (i : Fin n) : eval n m (push i.val r) e ≤ (e.budget b).atSize B :=
      ((ih (hpush i)).2 _ le_rfl).result
    have hc := Nat.mul_le_mul hn (show (e.budget b).atSize B ≤ (e.budget b).atSize B + 4 by omega)
    exact (fold_bound f _ hu).trans (by omega)

theorem polynomial (e : Expr) (b : Budget) :
    ∃ d : ℕ, ∀ (B n : ℕ) (m : Mem) (r : Regs),
      n ≤ b.atSize B → Fits m r (b.atSize B) →
      cost n e ≤ (B+2)^d ∧ Safe n m r ((B+2)^d) e := by
  obtain ⟨d,hd⟩ := (e.budget b).polynomial
  refine ⟨d,?_⟩
  intro B n m r hn h
  obtain ⟨hc,hs⟩ := bounded e b hn h
  exact ⟨hc.trans (hd B), hs _ (hd B)⟩

end WienerOrientations.Word
