module
public import Patience.OrdersSplitFactorRowSite

/-! # Source-exact exhaustive inner factor-pair scan -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowMachine

open SquareWitnessSelector (nextWord)

/-- This is the inner scan body occurring literally in Gates.splitRun.
The numerical subtotal is deliberately not a physical output. -/
def sourceRow {a d : ℕ} (w : Word a) (u : Word d) : Bool × ℕ :=
  Gates.scan (· && ·) true (fun v => let z := Gates.productRun w u v; (!z.1,z.2+1))
    (words (a-d))

theorem sourceRow_bit {a d : ℕ} (w : Word a) (u : Word d) :
    (sourceRow w u).1=(words (a-d)).all (noProduct w u) := by
  rw [sourceRow,Gates.scan_all]
  rfl

theorem candidate_loop {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (vs : List (Word (a-d))) (acc : Bool)
    (hc : (v::vs).IsChain nextWord)
    (hl : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate (a-d) 2)) :
    ∃ k≤(v::vs).length*sitePrice a (a-d), ∃ last,
      run k (testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) acc) =
      finish (TernaryIterator.encode w) (TernaryIterator.encode u)
        (List.replicate (a-d) 0) (acc && (v::vs).all (noProduct w u)) last := by
  induction vs generalizing v acc with
  | nil =>
    have hv : TernaryIterator.encode v=List.replicate (a-d) 2 := by simpa using hl
    obtain ⟨k,hk,h⟩ := final_product hd w u v acc hv
    refine ⟨k,by simpa using hk,(Gates.productRun w u v).1,?_⟩
    simpa only [List.all_cons,List.all_nil,Bool.and_true] using h
  | cons q qs ih =>
    obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
    have last' : (q::qs).getLast?.map TernaryIterator.encode=some (List.replicate (a-d) 2) := by
      simpa using hl
    obtain ⟨n,hn',en⟩ := next_product hd w u v q acc hn
    obtain ⟨k,hk,b,ek⟩ := ih q (acc && noProduct w u v) ht last'
    refine ⟨n+k,?_ ,b,?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    · rw [run_add,en]
      simpa only [List.all_cons,Bool.and_assoc] using ek

/-- Exact physical Boolean of the existing exhaustive v scan for fixed
w/u. Both original inputs remain, and v is zero after overflow. No
source list, supplied index, or prepared degree count is assumed. -/
theorem row_input {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d) :
    ∃ k≤8*a+4+3^(a-d)*sitePrice a (a-d), ∃ last,
      run k (start (TernaryIterator.encode w) (TernaryIterator.encode u)) =
      finish (TernaryIterator.encode w) (TernaryIterator.encode u)
        (List.replicate (a-d) 0) (sourceRow w u).1 last := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  have hw : ws.length=a := TernaryIterator.encode_length w
  have hu : us.length=d := TernaryIterator.encode_length u
  have hf := TernaryIterator.encoded_first (a-d)
  have hl := TernaryIterator.encoded_last (a-d)
  have hc := TernaryIterator.words_ready (a-d)
  have hs := seed_input ws us (by omega)
  rw [hw,hu] at hs
  obtain ⟨n,hn,en⟩ := hs
  rw [sourceRow_bit]
  cases e : words (a-d) with
  | nil =>
    have hh := words_length (a-d)
    rw [e,List.length_nil] at hh
    have p : 0<3^(a-d) := by positivity
    omega
  | cons v vs =>
    have hv : TernaryIterator.encode v=List.replicate (a-d) 0 := by
      simpa [TernaryIterator.encodedWords,e] using hf
    have hz : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate (a-d) 2) := by
      rw [←List.getLast?_map,←e]
      exact hl
    obtain ⟨r,hr,b,er⟩ := candidate_loop hd w u v vs true (e ▸ hc) hz
    have len : (v::vs).length=3^(a-d) := e ▸ words_length (a-d)
    refine ⟨n+r,by rw [len] at hr; omega,b,?_⟩
    rw [run_add n r,en,←hv,er]
    simp only [Bool.true_and]
    rw [hv]

end Patience.Orders.FieldSearch.SplitFactorRowMachine
