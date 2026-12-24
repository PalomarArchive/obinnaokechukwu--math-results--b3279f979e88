module
public import Patience.OrdersTernaryIterator
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Chain

/-! # The bit-stack iterator is the exact source word enumeration
The existing words list has three ascending head digits per tail word.
The adjacency proof is about this list itself, not a competing ordering. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryIterator

/-- The physical representation lists coefficients in increasing index. -/
def encode {a : ℕ} (w : Word a) : List K := List.ofFn w

theorem encode_length {a : ℕ} (w : Word a) : (encode w).length=a := List.length_ofFn

theorem encode_get {a : ℕ} (w : Word a) (i : Fin a) :
    (encode w)[i.val]'(by rw [encode_length]; exact i.isLt)=w i := by
  simp [encode]

theorem encode_injective (a : ℕ) : Function.Injective (encode (a:=a)) := List.ofFn_injective

theorem encode_cons {a : ℕ} (x : K) (w : Word a) : encode (Fin.cons x w)=x::encode w := by
  simp [encode,List.ofFn_succ]

def encodedWords (a : ℕ) : List (List K) := (words a).map encode

def blocks (xs : List (List K)) : List (List K) :=
  xs.flatMap (fun u => [0::u,1::u,2::u])

theorem encodedWords_succ (a : ℕ) : encodedWords (a+1)=blocks (encodedWords a) := by
  unfold encodedWords blocks
  simp [words,List.map_flatMap,List.flatMap_map,encode_cons]

def Adj (u v : List K) : Prop := carry true u=(v,false)

theorem firstDigitEdges (x : List K) :
    Adj (0::x) (1::x) ∧ Adj (1::x) (2::x) := by
  have h02 : (0:K)≠2 := by decide
  have h12 : (1:K)≠2 := by decide
  have h11 : (1:K)+1=2 := by decide
  simp [Adj,carry,digit,carry_false,h02,h12,h11]

theorem advanceBlock {x y : List K} (h : Adj x y) :
    Adj (2::x) (0::y) := by
  simp [Adj,carry,digit,show carry true x=(y,false) from h]

theorem block_chain (xs : List (List K)) (h : xs.IsChain Adj) :
    (blocks xs).IsChain Adj := by
  induction xs with
  | nil => exact List.isChain_nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      change List.IsChain Adj [(0::x),(1::x),(2::x)]
      simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using firstDigitEdges x
    | cons y ys =>
      obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp h
      have hi := ih ht
      change List.IsChain Adj ((0::x)::(1::x)::(2::x)::(0::y)::(1::y)::(2::y)::blocks ys)
      simp only [List.isChain_cons_cons]
      have he := firstDigitEdges x
      change List.IsChain Adj ((0::y)::(1::y)::(2::y)::blocks ys) at hi
      exact ⟨he.1,he.2,advanceBlock hxy,
        (List.isChain_cons_cons.mp hi).1,
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hi).2).1,
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hi).2).2⟩

theorem encoded_chain (a : ℕ) : (encodedWords a).IsChain Adj := by
  induction a with
  | zero => exact List.isChain_singleton _
  | succ a ih => rw [encodedWords_succ]; exact block_chain _ ih

theorem blocks_head (xs : List (List K)) :
    (blocks xs).head?=xs.head?.map (0::·) := by
  cases xs <;> rfl

theorem blocks_last (xs : List (List K)) :
    (blocks xs).getLast?=xs.getLast?.map (2::·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ([(0::x),(1::x),(2::x)]++blocks xs).getLast?=((x::xs).getLast?).map (2::·)
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.getLast?_append,ih]
      cases he : (y::ys).getLast? with
      | none => simp at he
      | some u => simp [he]

theorem encoded_first (a : ℕ) : (encodedWords a).head?=some (List.replicate a 0) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [encodedWords_succ,blocks_head,ih,List.replicate_succ]

theorem encoded_last (a : ℕ) : (encodedWords a).getLast?=some (List.replicate a 2) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [encodedWords_succ,blocks_last,ih,List.replicate_succ]

theorem carry_top (a : ℕ) : carry true (List.replicate a 2)=(List.replicate a 0,true) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,carry,digit,ih]

/-- The actual machine returns each successive source word on the same
stack in 4a+2 moves, with empty scratch and a success indication. -/
theorem words_ready (a : ℕ) :
    (words a).IsChain (fun w v =>
      run (4*a+2) (start (encode w))=⟨.ready false,encode v,[]⟩) := by
  apply List.isChain_of_isChain_map encode _ (encoded_chain a)
  intro u v h
  have he := word_run (encode u)
  rw [encode_length] at he
  rw [show carry true (encode u)=(encode v,false) from h] at he
  exact he

/-- A further control transition restarts the iterator, with its next
word already in place. No copying between calls is presumed free. -/
theorem words_restart (a : ℕ) :
    (words a).IsChain (fun w v => run (4*a+3) (start (encode w))=start (encode v)) := by
  apply (words_ready a).imp
  intro u v h
  rw [show 4*a+3=(4*a+2)+1 by omega,run_add,h]
  rfl

theorem terminal_run (a : ℕ) :
    run (4*a+2) (start (List.replicate a 2))=⟨.ready true,List.replicate a 0,[]⟩ := by
  have h := word_run (List.replicate a (2:K))
  simpa only [List.length_replicate,carry_top] using h

end Patience.Orders.FieldSearch.TernaryIterator
