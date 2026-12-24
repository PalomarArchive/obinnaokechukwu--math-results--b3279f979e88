module
public import Patience.OrdersBinaryWord

/-! # Actual rescale of the selected-order word to a raw width
Drive the scan from a genuinely stored target-width template, taking
one source low bit per template bit (or zero after source exhaustion).
Retire excess source bits, actually restore the template, and reverse
the newly generated low-endian output. No external width token tape
or uncharged truncation is used. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePhysicalResize

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Phase | target | save (b : Bool) | source | emit (b : Bool)
  | drain | restore | put (b : Bool) | reverse | out (b : Bool) | done
deriving DecidableEq, Repr

private def code : Phase → Fin 10 × Bool
  | .target => (0,false)
  | .save b => (1,b)
  | .source => (2,false)
  | .emit b => (3,b)
  | .drain => (4,false)
  | .restore => (5,false)
  | .put b => (6,b)
  | .reverse => (7,false)
  | .out b => (8,b)
  | .done => (9,false)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h; cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  target : Word
  source : Word
  saved : Word
  rev : Word
  output : Word
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .target =>
    match c.target with
    | [] => {c with pc := .drain}
    | b::bs => {c with pc := .save b,target := bs}
  | .save b => {c with pc := .source,saved := b::c.saved}
  | .source =>
    match c.source with
    | [] => {c with pc := .emit false}
    | b::bs => {c with pc := .emit b,source := bs}
  | .emit b => {c with pc := .target,rev := b::c.rev}
  | .drain =>
    match c.source with
    | [] => {c with pc := .restore}
    | _::bs => {c with source := bs}
  | .restore =>
    match c.saved with
    | [] => {c with pc := .reverse}
    | b::bs => {c with pc := .put b,saved := bs}
  | .put b => {c with pc := .restore,target := b::c.target}
  | .reverse =>
    match c.rev with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .out b,rev := bs}
  | .out b => {c with pc := .reverse,output := b::c.output}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (t s : Word) : Config := ⟨.target,t,s,[],[],[]⟩

def result (q : Config) : Option (Word × Word) :=
  match q.pc with
  | .done => some (q.target,q.output)
  | _ => none

def fill : ℕ → Word → Word
  | 0,_ => []
  | n+1,[] => false::fill n []
  | n+1,b::bs => b::fill n bs

theorem fill_bits (n : ℕ) (s : Word) : fill n s=bits n (value s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => simp only [fill,ih,value,bits,Nat.zero_div,Nat.zero_mod]; rfl
    | cons b bs =>
      have hd : (b.toNat+2*value bs)/2=value bs := by
        have : b.toNat<2 := by cases b <;> decide
        omega
      have hb : decide ((b.toNat+2*value bs)%2=1)=b := by
        cases b
        · apply decide_eq_false_iff_not.mpr
          simp only [Bool.toNat_false,Nat.zero_add]
          omega
        · apply decide_eq_true
          simp only [Bool.toNat_true]
          omega
      rw [fill,ih]
      change b::bits n (value bs)=
        decide ((b.toNat+2*value bs)%2=1)::bits n ((b.toNat+2*value bs)/2)
      rw [hb,hd]

theorem physical_scan (t s a rev : Word) :
    run (4*t.length+1) ⟨.target,t,s,a,rev,[]⟩=
      ⟨.drain,[],s.drop t.length,t.reverse++a,(fill t.length s).reverse++rev,[]⟩ := by
  induction t generalizing s a rev with
  | nil => rfl
  | cons b ts ih =>
    rw [List.length_cons,show 4*(ts.length+1)+1=4+(4*ts.length+1) by omega,run_add]
    cases s with
    | nil =>
      change run (4*ts.length+1) ⟨.target,ts,[],b::a,false::rev,[]⟩=_
      rw [ih]
      simp only [List.drop_nil,List.reverse_cons,List.append_assoc,List.singleton_append,fill]
    | cons c cs =>
      change run (4*ts.length+1) ⟨.target,ts,cs,b::a,c::rev,[]⟩=_
      rw [ih]
      simp only [List.drop_succ_cons,List.reverse_cons,List.append_assoc,List.singleton_append,fill]

theorem physical_drain (s a rev : Word) :
    run (s.length+1) ⟨.drain,[],s,a,rev,[]⟩=⟨.restore,[],[],a,rev,[]⟩ := by
  induction s with
  | nil => rfl
  | cons _ xs ih => exact ih

theorem physical_restore (t a rev : Word) :
    run (2*a.length+1) ⟨.restore,t,[],a,rev,[]⟩=
      ⟨.reverse,a.reverse++t,[],[],rev,[]⟩ := by
  induction a generalizing t with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,show 2*(a.length+1)+1=2+(2*a.length+1) by omega,run_add]
    change run (2*a.length+1) ⟨.restore,b::t,[],a,rev,[]⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_reverse (rev t o : Word) :
    run (2*rev.length+1) ⟨.reverse,t,[],[],rev,o⟩=
      ⟨.done,t,[],[],[],rev.reverse++o⟩ := by
  induction rev generalizing o with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.reverse,t,[],[],bs,b::o⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (s w : ℕ) := s+8*w+4

theorem physical_resize (t s : Word) :
    ∃ k≤price s.length t.length,
      run k (start t s)=⟨.done,t,[],[],[],bits t.length (value s)⟩ := by
  let r := (bits t.length (value s)).reverse
  have h0 := physical_scan t s [] []
  simp only [fill_bits,List.append_nil] at h0
  have h1 := physical_drain (s.drop t.length) t.reverse r
  have h2 := physical_restore [] t.reverse r
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3 := physical_reverse r t []
  simp only [r,List.length_reverse,bits_length,List.reverse_reverse,List.append_nil] at h3
  let i := 4*t.length+1
  let j := (s.drop t.length).length+1
  let k := 2*t.length+1
  have hs : (s.drop t.length).length≤s.length := by rw [List.length_drop]; omega
  refine ⟨i+j+k+k,?_,?_⟩
  · unfold price i j k; omega
  · unfold start
    rw [run_add (i+j+k) k,run_add (i+j) k,run_add i j,h0,h1,h2,h3]

theorem physical_resize_bits {u w a : ℕ} (t : Word) (ht : t.length=w) (ha : a<2^u) :
    ∃ k≤price u w, run k (start t (bits u a))=⟨.done,t,[],[],[],bits w a⟩ := by
  simpa only [bits_length,ht,value_bits ha] using physical_resize t (bits u a)

end Patience.Orders.Query.RecipePhysicalResize
