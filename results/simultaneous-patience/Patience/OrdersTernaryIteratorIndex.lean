module
public import Patience.OrdersTernaryIteratorWords

/-! # Repeated physical iteration visits each source word in place
The index is used only in the proof of the observation time. The machine
does not store, convert, or use an index as a free operation. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryIterator

theorem encodedWords_length (a : ℕ) : (encodedWords a).length=3^a := by
  simp [encodedWords,words_length]

theorem encoded_restart (a : ℕ) :
    (encodedWords a).IsChain (fun u v => run (4*a+3) (start u)=start v) :=
  (List.isChain_map encode).2 (words_restart a)

theorem run_chain_index (m : ℕ) (u : List K) (tail : List (List K))
    (h : (u::tail).IsChain (fun u v => run m (start u)=start v)) (i : ℕ)
    (hi : i<(u::tail).length) :
    run (i*m) (start u)=start ((u::tail)[i]) := by
  induction i generalizing u tail with
  | zero => simp [run]
  | succ i ih =>
    cases tail with
    | nil => simp at hi
    | cons v vs =>
      obtain ⟨hu,hv⟩ := List.isChain_cons_cons.mp h
      have hi' : i<(v::vs).length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
      rw [Nat.succ_mul,Nat.add_comm (i*m) m,run_add,hu]
      exact ih v vs hv hi'

/-- After i iterations, the word stack contains coefficient vector i of
the exact source list. Scratch is empty and the next pass can begin. -/
theorem index_run (a i : ℕ) (hi : i<(encodedWords a).length) :
    run (i*(4*a+3)) (start (List.replicate a 0))=start ((encodedWords a)[i]) := by
  have h := encoded_restart a
  have hs := encoded_first a
  generalize he : encodedWords a=ws at hi ⊢
  rw [he] at h hs
  cases ws with
  | nil => simp at hi
  | cons u tail =>
    change some u=some (List.replicate a 0) at hs
    have hu := Option.some.inj hs
    subst u
    exact run_chain_index _ _ _ h i hi

/-- The iterator stops only after the last source word is visited; its
last observation advances to a marked wrap, not another source word. -/
theorem enumeration_terminal (a : ℕ) :
    run ((3^a-1)*(4*a+3)+(4*a+2)) (start (List.replicate a 0))=
      ⟨.ready true,List.replicate a 0,[]⟩ := by
  let i := (encodedWords a).length-1
  have hl := encodedWords_length a
  have hp : 0<3^a := by positivity
  have hi : i<(encodedWords a).length := by dsimp [i]; omega
  have he : i=3^a-1 := by simp [i,hl]
  have hh := encoded_last a
  rw [List.getLast?_eq_getElem?] at hh
  change (encodedWords a)[i]?=some (List.replicate a 2) at hh
  rw [List.getElem?_eq_getElem hi] at hh
  have hv := Option.some.inj hh
  rw [←he,run_add,index_run a i hi,hv]
  exact terminal_run a

end Patience.Orders.FieldSearch.TernaryIterator
