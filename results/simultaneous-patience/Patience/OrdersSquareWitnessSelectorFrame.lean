module
public import Patience.OrdersSquareWitnessSelectorCorrect

/-! # Exact storage frame of the source inner square-witness selector

In particular on exhaustion only the wrapped-to-zero v bank is live
outside original operands. The outer controller can therefore reuse the
inner machine after physical cleanup without discarding hidden lists. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelector

def innerEnd (m x y : List K) (a : ℕ) (witness : Option (List K)) : Config :=
  match witness with
  | none =>
    {refused m x y (List.replicate a 0) with phase := .done, iter := .ready true, out := [false]}
  | some v =>
    let t := tested m x y v a true
    {t with phase := .done, scan := {t.scan with out := []}, out := [true]}

theorem accept_frame {a : ℕ} (m x y v : Word a) (h : squareWitness m x y v=true) :
    ∃ n≤selectPrice a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      innerEnd (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) a (some (TernaryIterator.encode v)) := by
  obtain ⟨n,hn,en⟩ := test_witness m x y v
  rw [h] at en
  refine ⟨n+2,by unfold selectPrice; omega,?_⟩
  rw [run_add n 2,en]
  rfl

theorem reject_frame {a : ℕ} (m x y v : Word a) (h : squareWitness m x y v=false)
    (hl : TernaryIterator.encode v=List.replicate a 2) :
    ∃ n≤selectPrice a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      innerEnd (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) a none := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := refuse_witness m x y v h
  let c := refused mw xw yw vw
  have hp : advanceLeft (iterView c)=4*a+2 := by
    change 4*vw.length+2*0+2=_
    rw [show vw.length=a from TernaryIterator.encode_length v]
  have ht : TernaryIterator.run (4*a+2) (iterView c)=⟨.ready true,List.replicate a 0,[]⟩ := by
    change TernaryIterator.run (4*a+2) (TernaryIterator.start (TernaryIterator.encode v))=_
    rw [hl,TernaryIterator.terminal_run]
  have he := advance_run (4*a+2) c _ rfl hp ht
  refine ⟨n+(4*a+2)+2,by unfold selectPrice; omega,?_⟩
  rw [run_add (n+(4*a+2)) 2,run_add n (4*a+2),en]
  change run 2 (run (4*a+2) c)=_
  rw [he]
  rfl

theorem candidate_loop_frame {a : ℕ} (m x y v : Word a) (vs : List (Word a))
    (hc : (v::vs).IsChain nextWord)
    (hl : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate a 2)) :
    ∃ k≤(v::vs).length*selectPrice a,
      run k (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      innerEnd (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) a (((v::vs).find? (squareWitness m x y)).map TernaryIterator.encode) := by
  induction vs generalizing v with
  | nil =>
    cases hs : squareWitness m x y v
    · have hv : TernaryIterator.encode v=List.replicate a 2 := by simpa using hl
      obtain ⟨k,hk,h⟩ := reject_frame m x y v hs hv
      exact ⟨k,by simpa using hk,by simpa [List.find?,hs] using h⟩
    · obtain ⟨k,hk,h⟩ := accept_frame m x y v hs
      exact ⟨k,by simpa using hk,by simpa [List.find?,hs] using h⟩
  | cons q qs ih =>
    cases hs : squareWitness m x y v
    · obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
      have last' : (q::qs).getLast?.map TernaryIterator.encode=some (List.replicate a 2) := by
        simpa using hl
      obtain ⟨n,hn',en⟩ := reject_advance m x y v q hs hn
      obtain ⟨k,hk,ek⟩ := ih q ht last'
      refine ⟨n+k,?_ ,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · rw [run_add,en]
        simpa [List.find?,hs] using ek
    · obtain ⟨k,hk,h⟩ := accept_frame m x y v hs
      refine ⟨k,hk.trans ?_,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · simpa [List.find?,hs] using h

theorem select_inner_frame {a : ℕ} (m x y : Word a) :
    ∃ k≤5*a+2+3^a*selectPrice a,
      run k (start (TernaryIterator.encode m) (TernaryIterator.encode x) (TernaryIterator.encode y)) =
      innerEnd (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) a (((words a).find? (squareWitness m x y)).map TernaryIterator.encode) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  have hy : yw.length=a := TernaryIterator.encode_length y
  have hf := TernaryIterator.encoded_first a
  have hl := TernaryIterator.encoded_last a
  have hc := TernaryIterator.words_ready a
  cases e : words a with
  | nil =>
    have hh := words_length a
    rw [e,List.length_nil] at hh
    have p : 0<3^a := by positivity
    omega
  | cons v vs =>
    have hv : TernaryIterator.encode v=List.replicate a 0 := by
      simpa [TernaryIterator.encodedWords,e] using hf
    have hz : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate a 2) := by
      rw [←List.getLast?_map,←e]
      exact hl
    obtain ⟨r,hr,er⟩ := candidate_loop_frame m x y v vs (e ▸ hc) hz
    have len : (v::vs).length=3^a := e ▸ words_length a
    have e₁ : run (5*a+2) (start mw xw yw)=testReady mw xw yw (TernaryIterator.encode v) := by
      simpa only [hy,hv] using seed_input mw xw yw
    refine ⟨5*a+2+r,by rw [len] at hr; omega,?_⟩
    change run (5*a+2+r) (start mw xw yw)=_
    rw [run_add (5*a+2) r,e₁]
    exact er

end Patience.Orders.FieldSearch.SquareWitnessSelector
