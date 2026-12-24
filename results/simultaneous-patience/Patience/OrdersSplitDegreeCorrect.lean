module
public import Patience.OrdersSplitDegreeSite

/-! # Exact exhaustive degree-fixed modulus split -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitDegreeMachine

open SquareWitnessSelector (nextWord)
open SplitFactorRowMachine (sourceRow)

theorem candidate_loop {a d : ℕ} (hd : d≤a) (w : Word a)
    (u : Word d) (us : List (Word d)) (acc : Bool)
    (hc : (u::us).IsChain nextWord)
    (hl : ((u::us).getLast?).map TernaryIterator.encode=some (List.replicate d 2)) :
    ∃ k≤(u::us).length*sitePrice a d, ∃ b last,
      run k (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) =
      finish (TernaryIterator.encode w) (List.replicate d 0)
        (acc && (u::us).all (fun z => (sourceRow w z).1)) b last := by
  induction us generalizing u acc with
  | nil =>
    have hu : TernaryIterator.encode u=List.replicate d 2 := by simpa using hl
    obtain ⟨k,hk,b,h⟩ := final_row hd w u acc hu
    refine ⟨k,by simpa using hk,(sourceRow w u).1,b,?_⟩
    simpa only [List.all_cons,List.all_nil,Bool.and_true] using h
  | cons v vs ih =>
    obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
    have last' : (v::vs).getLast?.map TernaryIterator.encode=some (List.replicate d 2) := by
      simpa using hl
    obtain ⟨n,hn',en⟩ := next_row hd w u v acc hn
    obtain ⟨k,hk,b,last,ek⟩ := ih v (acc && (sourceRow w u).1) ht last'
    refine ⟨n+k,?_ ,b,last,?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    · rw [run_add,en]
      simpa only [List.all_cons,Bool.and_assoc] using ek

theorem source_split_positive {a : ℕ} (w : Word a) (d : Fin a) (hd : d.val≠0) :
    (Gates.splitRun w d).1=(words d.val).all (fun u => (sourceRow w u).1) := by
  simp only [Gates.splitRun,hd,ite_false,Gates.scan_all,sourceRow]

/-- Exact frame for the complete positive-degree source split. At
terminal overflow only the preserved w and wrapped u are live outside
the emitted Boolean. The two final finite accumulator bits are explicit. -/
theorem split_positive_input {a : ℕ} (w : Word a) (d : Fin a) (hd : 0<d.val) :
    ∃ k≤2*d.val+1+3^d.val*sitePrice a d.val, ∃ b last,
      run k (start (TernaryIterator.encode w) (List.replicate d.val ())) =
      finish (TernaryIterator.encode w) (List.replicate d.val 0) (Gates.splitRun w d).1 b last := by
  let ws := TernaryIterator.encode w
  have hf := TernaryIterator.encoded_first d.val
  have hl := TernaryIterator.encoded_last d.val
  have hc := TernaryIterator.words_ready d.val
  rw [source_split_positive w d (by omega)]
  cases e : words d.val with
  | nil =>
    have hh := words_length d.val
    rw [e,List.length_nil] at hh
    have p : 0<3^d.val := by positivity
    omega
  | cons u us =>
    have hu : TernaryIterator.encode u=List.replicate d.val 0 := by
      simpa [TernaryIterator.encodedWords,e] using hf
    have hz : ((u::us).getLast?).map TernaryIterator.encode=some (List.replicate d.val 2) := by
      rw [←List.getLast?_map,←e]
      exact hl
    obtain ⟨r,hr,b,last,er⟩ := candidate_loop d.isLt.le w u us true (e ▸ hc) hz
    have len : (u::us).length=3^d.val := e ▸ words_length d.val
    have hs : run (2*d.val+1) (start ws (List.replicate d.val ()))=
        testReady ws (TernaryIterator.encode u) true := by
      rw [hu]
      exact seed_positive ws d.val hd
    refine ⟨2*d.val+1+r,by rw [len] at hr; omega,b,last,?_⟩
    rw [run_add (2*d.val+1) r,hs,er]
    simp only [Bool.true_and]

/-- Actual splitRun bit, including its degree-zero bypass. Its input is
a canonical w and one unary degree stack, which is consumed. The bound
covers every physical pair in a positive-degree exhaustive scan. -/
theorem splitRun_input {a : ℕ} (w : Word a) (d : Fin a) :
    ∃ k≤2*d.val+1+3^d.val*sitePrice a d.val,
      let z := run k (start (TernaryIterator.encode w) (List.replicate d.val ()))
      z.phase=.done ∧ z.out=[(Gates.splitRun w d).1] ∧ z.degree=[] ∧
        SplitFactorRowMachine.wordW z.row=TernaryIterator.encode w := by
  by_cases hd : d.val=0
  · have hp : 0<3^d.val := by positivity
    have hprice : 0<sitePrice a d.val := by unfold sitePrice; omega
    have hprod := Nat.mul_pos hp hprice
    refine ⟨2,by omega,?_⟩
    simp only [hd,List.replicate_zero,Gates.splitRun,ite_true]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨k,hk,b,t,h⟩ := split_positive_input w d (by omega)
    refine ⟨k,hk,?_⟩
    dsimp only
    rw [h]
    exact ⟨rfl,rfl,rfl,rfl⟩

end Patience.Orders.FieldSearch.SplitDegreeMachine
