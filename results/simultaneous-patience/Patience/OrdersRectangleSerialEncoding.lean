module
public import Patience.OrdersRectangleSerialInputTM2
public import Patience.OrdersRectangleSerialOutputTM2
public import Patience.OrdersGreedyBudget

/-! # Canonical external raw binary encoding and initial tape
The common width is the maximum of the six elementary binary lengths, not a
unary encoding of any input integer. The initial tape is the standard Mathlib
TM1 initialization of the actual serial input stack. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialInputTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

def widths (m n rank q i j : ℕ) : List ℕ :=
  [inputLength m,inputLength n,inputLength rank,inputLength q,inputLength i,inputLength j]

def commonWidth (m n rank q i j : ℕ) : ℕ :=
  (widths m n rank q i j).foldr max 0

def totalLength (m n rank q i j : ℕ) : ℕ :=
  (widths m n rank q i j).sum

private theorem max_fold_le_sum (xs : List ℕ) : xs.foldr max 0 ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.foldr_cons,List.sum_cons,max_le_iff]
    constructor <;> omega

private theorem le_max_fold {xs : List ℕ} {a : ℕ} (h : a∈xs) : a≤xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem width_bound (m n rank q i j : ℕ) :
    commonWidth m n rank q i j≤totalLength m n rank q i j := max_fold_le_sum _

theorem all_fit (m n rank q i j : ℕ) :
    ∀ x∈[m,n,rank,q,i,j], x<2^(commonWidth m n rank q i j) := by
  intro x h
  have hm : inputLength x∈widths m n rank q i j := by
    change inputLength x∈[inputLength m,inputLength n,inputLength rank,inputLength q,inputLength i,inputLength j]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) x).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_fold hm))

def encode (m n rank q i j : ℕ) : List (Option Bool) :=
  wire (commonWidth m n rank q i j) m n rank q i j

theorem encode_length (m n rank q i j : ℕ) :
    (encode m n rank q i j).length≤6*(totalLength m n rank q i j+1) := by
  rw [encode,wire_length]
  have h := width_bound m n rank q i j
  omega

theorem encode_exact_words (m n rank q i j : ℕ) :
    ∀ x∈[m,n,rank,q,i,j], value (bits (commonWidth m n rank q i j) x)=x :=
  fun x hx => value_bits (all_fit m n rank q i j x hx)

instance : Inhabited Phase := ⟨.read (front .rows)⟩

def inputTape (m n rank q i j : ℕ) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit none (encode m n rank q i j))

theorem inputTape_relation (m n rank q i j : ℕ) :
    TrCfg (initial (commonWidth m n rank q i j) m n rank q i j) (inputTape m n rank q i j) := by
  have h : TrCfg (TM2.init none (encode m n rank q i j) : Cfg) (inputTape m n rank q i j) :=
    @trCfg_init Bank Alphabet Phase Register _ _ _ none (encode m n rank q i j)
  have eq : (TM2.init none (encode m n rank q i j) : Cfg) =
      initial (commonWidth m n rank q i j) m n rank q i j := by
    unfold TM2.init initial
    congr 1
    funext k
    cases k <;> rfl
  rw [eq] at h
  exact h

/-- No assumed initial tape relation: the actual standard TM1 input
configuration is manufactured directly by the fixed finite-alphabet encoding. -/
theorem canonical_parse_one_tape (m n rank q i j : ℕ) :
    let w := commonWidth m n rank q i j
    let L := totalLength m n rank q i j
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤(12*L+11)*(2*(6*(L+1)+(12*L+11))+4),
      TrCfg ⟨some (.next (front .columnIndex)),none,endBanks w m n rank q i j⟩ y ∧
      Ticks (TM1.step (tr machine)) t (inputTape m n rank q i j) y := by
  intro w L
  obtain ⟨y,t,ht,hy,hr⟩ := parse_one_tape w m n rank q i j _ (inputTape_relation m n rank q i j)
  have hw : w≤L := width_bound m n rank q i j
  exact ⟨y,t,ht.trans (Nat.mul_le_mul (by omega) (by omega)),hy,hr⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

/-- The actual compiler has a finite reachable control support, not just
a bounded transition relation on arbitrary Lean configurations. -/
theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

end Patience.Orders.Query.RectangleSerialInputTM2
