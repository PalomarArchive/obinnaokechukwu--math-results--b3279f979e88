module
public import Patience.OrdersTensorStream
public import Patience.OrdersMultiplicationMachineInput
public import Patience.OrdersOracleLimits

/-! # Physical preparation from preselected factor records
Read the selected factors in right-to-left order. The incoming record
carries its actual encoded factor size (MSB first), unary degree ticks,
and finite source tag. Only the right suffix width is computed here.
Its bits are emitted into the outgoing record while rewiring the same
word, bit by bit, as the existing multiplier's first operand.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamGenerator

open Patience.Orders.Binary

abbrev Tag := FactorDispatchMachine.Tag
abbrev Word := List Bool
abbrev Payload := List TensorStreamMachine.Symbol
abbrev Mul := MultiplicationMachine.Config

inductive Symbol
  | beginFactor | sizeBit (b : Bool) | sizeEnd | tick | tag (t : Tag)
deriving DecidableEq, Repr

private def symbolCode : Symbol → Fin 5 × Bool × Option Tag
  | .beginFactor => (0,false,none)
  | .sizeBit b => (1,b,none)
  | .sizeEnd => (2,false,none)
  | .tick => (3,false,none)
  | .tag t => (4,false,some t)

instance : Finite Symbol := Finite.of_injective symbolCode
  (by intro x y h; cases x <;> cases y <;> simp_all [symbolCode,Prod.ext_iff])

inductive Phase
  | begin | readSize | putSize (b : Bool) | wordEnd | readWidth
  | emitWidth (b : Bool) | saveWidth (b : Bool) | degreeEnd | metadata
  | putTick | putTag (t : Tag) | multiply | clear | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 15 × Bool × Option Tag
  | .begin => (0,false,none)
  | .readSize => (1,false,none)
  | .putSize b => (2,b,none)
  | .wordEnd => (3,false,none)
  | .readWidth => (4,false,none)
  | .emitWidth b => (5,b,none)
  | .saveWidth b => (6,b,none)
  | .degreeEnd => (7,false,none)
  | .metadata => (8,false,none)
  | .putTick => (9,false,none)
  | .putTag t => (10,false,some t)
  | .multiply => (11,false,none)
  | .clear => (12,false,none)
  | .done => (13,false,none)
  | .invalid => (14,false,none)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  source : List Symbol
  mul : Mul
  out : Payload
deriving DecidableEq, Repr

abbrev Control := Phase × MultiplicationMachine.Phase × AdditionMachine.Control

def control (c : Config) : Control := ⟨c.phase,c.mul.pc,c.mul.sub.pc⟩

def step (c : Config) : Config :=
  match c.phase with
  | .begin =>
    match c.source with
    | [] => {c with phase := .done}
    | .beginFactor::xs => {c with phase := .readSize, source := xs}
    | _ => {c with phase := .invalid}
  | .readSize =>
    match c.source with
    | .sizeBit b::xs => {c with phase := .putSize b, source := xs}
    | .sizeEnd::xs => {c with phase := .wordEnd, source := xs}
    | _ => {c with phase := .invalid}
  | .putSize b =>
    {c with phase := .readSize, mul := {c.mul with factor := b::c.mul.factor}}
  | .wordEnd => {c with phase := .readWidth, out := .wordEnd::c.out}
  | .readWidth =>
    match c.mul.accumulator with
    | [] => {c with phase := .degreeEnd}
    | b::bs => {c with phase := .emitWidth b, mul := {c.mul with accumulator := bs}}
  | .emitWidth b => {c with phase := .saveWidth b, out := .digit b::c.out}
  | .saveWidth b =>
    {c with phase := .readWidth, mul := {c.mul with multiplier := b::c.mul.multiplier}}
  | .degreeEnd => {c with phase := .metadata, out := .degreeEnd::c.out}
  | .metadata =>
    match c.source with
    | .tick::xs => {c with phase := .putTick, source := xs}
    | .tag t::xs => {c with phase := .putTag t, source := xs}
    | _ => {c with phase := .invalid}
  | .putTick => {c with phase := .metadata, out := .tick::c.out}
  | .putTag t =>
    { c with
      phase := .multiply
      mul := {c.mul with pc := .initRead}
      out := .tag t::c.out }
  | .multiply =>
    if c.mul.pc=.done then {c with phase := .clear}
    else {c with mul := MultiplicationMachine.step c.mul}
  | .clear =>
    match c.mul.factor with
    | [] => {c with phase := .begin}
    | _::xs => {c with mul := {c.mul with factor := xs}}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def state (xs : List Symbol) (acc : Word) (out : Payload) : Config :=
  ⟨.begin,xs,⟨.done,[],[],acc,[],[],MultiplicationMachine.cleanInner⟩,out⟩

def metadata (f : Factor) : List Symbol :=
  List.replicate (FactorDispatchMachine.degree f).length .tick++[.tag (FactorDispatchMachine.tag f)]

def inputRecord (w : ℕ) (f : Factor) : List Symbol :=
  .beginFactor :: (bits (w+1) (size f)).reverse.map .sizeBit ++ .sizeEnd :: metadata f

def input (w : ℕ) : List Factor → List Symbol
  | [] => []
  | f::fs => input w fs++inputRecord w f

def start (w : ℕ) (fs : List Factor) : Config :=
  state (input w fs) (bits (w+1) 1) []

theorem read_sizes (xs : Word) (rest : List Symbol) (c : Mul) (out : Payload) :
    run (2*xs.length+1) ⟨.readSize,xs.map .sizeBit++ .sizeEnd::rest,c,out⟩ =
      ⟨.wordEnd,rest,{c with factor := xs.reverse++c.factor},out⟩ := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.readSize,bs.map .sizeBit++ .sizeEnd::rest,
      {c with factor := b::c.factor},out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem emit_width (c : Mul) (xs : Word) (rest : List Symbol) (out : Payload) :
    run (3*xs.length+1) ⟨.readWidth,rest,{c with accumulator := xs},out⟩ =
      ⟨.degreeEnd,rest,{c with multiplier := xs.reverse++c.multiplier, accumulator := []},
        xs.reverse.map .digit++out⟩ := by
  induction xs generalizing c out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 3*(bs.length+1)+1=3+(3*bs.length+1) by omega,run_add]
    change run (3*bs.length+1) ⟨.readWidth,rest,
      {{c with multiplier := b::c.multiplier} with accumulator := bs}, .digit b::out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.map_append,
      List.map_singleton,List.append_assoc,List.singleton_append]

theorem emit_metadata (a : ℕ) (t : Tag) (rest : List Symbol) (c : Mul) (out : Payload) :
    run (2*a+2) ⟨.metadata,List.replicate a .tick++ .tag t::rest,c,out⟩ =
      ⟨.multiply,rest,{c with pc := .initRead},.tag t::List.replicate a .tick++out⟩ := by
  induction a generalizing out with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1)+2=2+(2*a+2) by omega,run_add,List.replicate_succ]
    change run (2*a+2) ⟨.metadata,List.replicate a .tick++ .tag t::rest,c,.tick::out⟩=_
    rw [ih]
    have he : List.replicate a TensorStreamMachine.Symbol.tick++ .tick::out=
        List.replicate (a+1) .tick++out := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    simp only [List.cons_append,he]

theorem multiply_done_stable (n : ℕ) (c : Mul) (h : c.pc=.done) :
    MultiplicationMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [MultiplicationMachine.run,MultiplicationMachine.step,h] using ih

theorem lift_product (n : ℕ) (c d : Mul) (rest : List Symbol) (out : Payload)
    (h : MultiplicationMachine.run n c=d) :
    ∃ k≤n, run k ⟨.multiply,rest,c,out⟩=⟨.multiply,rest,d,out⟩ := by
  induction n generalizing c with
  | zero =>
    change c=d at h
    subst d
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases he : c.pc=.done
    · rw [multiply_done_stable _ c he] at h
      subst d
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,ek⟩ := ih (MultiplicationMachine.step c) h
      exact ⟨k+1,by omega,by simpa only [run,step,he,ite_false] using ek⟩

theorem clear_product (xs : Word) (acc : Word) (rest : List Symbol) (out : Payload) :
    run (xs.length+1) ⟨.clear,rest,⟨.done,[],xs,acc,[],[],MultiplicationMachine.cleanInner⟩,out⟩ =
      state rest acc out := by
  induction xs with
  | nil => rfl
  | cons b bs ih => exact ih


theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

theorem emitted_record (f : Factor) (ds : Word) (out : Payload) :
    .tag (FactorDispatchMachine.tag f) ::
      List.replicate (FactorDispatchMachine.degree f).length .tick++
      .degreeEnd :: ds.reverse.map .digit++ .wordEnd::out =
      TensorStreamMachine.record f ds++out := by
  have h (xs : List Unit) :
      xs.map (fun _ => TensorStreamMachine.Symbol.tick)=List.replicate xs.length .tick := by
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,ih]
  simp only [TensorStreamMachine.record,h,List.cons_append,List.append_assoc,List.nil_append]

def generationCharge (w : ℕ) (f : Factor) :=
  6*(w+1)+2*(FactorDispatchMachine.degree f).length+9+
    MultiplicationMachine.productPrice (w+1) (w+1)

set_option maxHeartbeats 500000 in
theorem generate_record {w n : ℕ} (f : Factor) (h : size f*n<2^(w+1))
    (hn : 0<n) (rest : List Symbol) (out : Payload) :
    ∃ ticks≤generationCharge w f,
      run ticks (state (inputRecord w f++rest) (bits (w+1) n) out)=
        state rest (bits (w+1) (size f*n)) (TensorStreamMachine.record f (bits (w+1) n)++out) := by
  let ds := bits (w+1) n
  let fs := bits (w+1) (size f)
  let fdeg := (FactorDispatchMachine.degree f).length
  let tag := FactorDispatchMachine.tag f
  let src := List.replicate fdeg Symbol.tick++ .tag tag::rest
  let old : Mul := ⟨.done,[],[],ds,[],[],MultiplicationMachine.cleanInner⟩
  let got : Mul := {old with factor := fs}
  let wired : Mul := {got with multiplier := ds.reverse, accumulator := []}
  let output := TensorStreamMachine.record f ds++out
  have hstart : run 1 (state (inputRecord w f++rest) ds out)=
      ⟨.readSize,fs.reverse.map .sizeBit++ .sizeEnd::src,old,out⟩ := by
    simp only [run,step,state,inputRecord,metadata,List.cons_append,List.append_assoc,List.nil_append,fs,src,old,fdeg,tag]
  have hp := read_sizes fs.reverse src old out
  simp only [List.length_reverse,List.reverse_reverse, List.append_nil,old,fs,bits_length] at hp
  change run (2*(w+1)+1) ⟨.readSize,fs.reverse.map .sizeBit++ .sizeEnd::src,old,out⟩=
    ⟨.wordEnd,src,got,out⟩ at hp
  have hell : run 1 ⟨.wordEnd,src,got,out⟩ = ⟨.readWidth,src,got,.wordEnd::out⟩ := rfl
  have he := emit_width got ds src (.wordEnd::out)
  simp only [ds,bits_length,got,old,List.append_nil] at he
  change run (3*(w+1)+1) ⟨.readWidth,src,got,.wordEnd::out⟩ =
    ⟨.degreeEnd,src,wired,ds.reverse.map .digit++ .wordEnd::out⟩ at he
  have hdm : run 1 ⟨.degreeEnd,src,wired,ds.reverse.map .digit++ .wordEnd::out⟩=
    ⟨.metadata,src,wired,.degreeEnd::ds.reverse.map .digit++ .wordEnd::out⟩ := rfl
  have hm := emit_metadata fdeg tag rest wired (.degreeEnd::ds.reverse.map .digit++ .wordEnd::out)
  have hout : .tag tag::List.replicate fdeg .tick++
      (.degreeEnd::ds.reverse.map .digit++ .wordEnd::out)=output := by
    simpa only [List.cons_append,List.append_assoc] using emitted_record f ds out
  rw [hout] at hm
  change run (2*fdeg+2) ⟨.metadata,src,wired,.degreeEnd::ds.reverse.map .digit++ .wordEnd::out⟩=
    ⟨.multiply,rest,MultiplicationMachine.start ds.reverse fs,output⟩ at hm
  have hf : size f<2^(w+1) := (Nat.le_mul_of_pos_right _ hn).trans_lt h
  have hn' : n<2^(w+1) := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt h
  let result := bits (w+1) (size f*n)
  let terminal : Mul := ⟨.done,[],fs,result,[],[],MultiplicationMachine.cleanInner⟩
  have hprod : MultiplicationMachine.run (MultiplicationMachine.productPrice (w+1) (w+1))
      (MultiplicationMachine.start ds.reverse fs)=terminal := by
    simpa only [terminal,ds,fs,result,Nat.mul_comm] using
      MultiplicationMachine.mulW_input_value (w+1) n (size f) hn' hf (by rwa [Nat.mul_comm])
  obtain ⟨k,hk,hkRun⟩ := lift_product _ _ _ rest output hprod
  have hclear : run 1 ⟨.multiply,rest,terminal,output⟩=⟨.clear,rest,terminal,output⟩ := rfl
  have hfinish : run (w+1+1) ⟨.clear,rest,terminal,output⟩=state rest result output := by
    simpa only [fs,bits_length,terminal] using clear_product fs result rest output
  refine ⟨1+(2*(w+1)+1)+1+(3*(w+1)+1)+1+(2*fdeg+2)+k+1+(w+1+1),?_,?_⟩
  · unfold generationCharge
    change _≤6*(w+1)+2*fdeg+9+MultiplicationMachine.productPrice (w+1) (w+1)
    omega
  · exact join (join (join (join (join (join (join (join hstart hp) hell) he) hdm) hm)
      hkRun) hclear) hfinish

def prefixCharge (w : ℕ) (fs : List Factor) : ℕ := (fs.map (generationCharge w)).sum

theorem generate_prefix {w : ℕ} (fs : List Factor) (hf : width fs<2^(w+1)) (rest : List Symbol) :
    ∃ n≤prefixCharge w fs,
      run n (state (input w fs++rest) (bits (w+1) 1) [])=
        state rest (bits (w+1) (width fs)) (TensorStreamMachine.prepared w fs) := by
  induction fs generalizing rest with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons f fs ih =>
    have hTail : width fs<2^(w+1) := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hf
    obtain ⟨n,hn,hp⟩ := ih hTail (inputRecord w f++rest)
    obtain ⟨k,hk,he⟩ := generate_record f hf (width_pos fs) rest (TensorStreamMachine.prepared w fs)
    refine ⟨n+k,?_,?_⟩
    · simp only [prefixCharge,List.map_cons,List.sum_cons] at *
      omega
    · simpa only [input,List.append_assoc,TensorStreamMachine.prepared,width] using join hp he

theorem generates_prepared {w : ℕ} (fs : List Factor) (hf : width fs<2^(w+1)) :
    ∃ n≤prefixCharge w fs+1, run n (start w fs)=
      ⟨.done,[],⟨.done,[],[],bits (w+1) (width fs),[],[],MultiplicationMachine.cleanInner⟩,
        TensorStreamMachine.prepared w fs⟩ := by
  obtain ⟨n,hn,h⟩ := generate_prefix fs hf []
  have g : run 1 (state [] (bits (w+1) (width fs)) (TensorStreamMachine.prepared w fs))=
      ⟨.done,[],⟨.done,[],[],bits (w+1) (width fs),[],[],MultiplicationMachine.cleanInner⟩,
        TensorStreamMachine.prepared w fs⟩ := rfl
  exact ⟨n+1,by omega,by simpa only [start,List.append_nil] using join h g⟩


theorem generation_charge_expanded (w : ℕ) (f : Factor) :
    generationCharge w f=
      20*(w+1)^2+23*(w+1)+12+2*(FactorDispatchMachine.degree f).length := by
  rw [generationCharge,MultiplicationMachine.sameWidth_price]
  omega

theorem generation_list_cap (w B : ℕ) (fs : List Factor)
    (cap : ∀ f∈fs, (FactorDispatchMachine.degree f).length≤B) :
    prefixCharge w fs≤fs.length*(20*(w+1)^2+23*(w+1)+12+2*B) := by
  induction fs with
  | nil => simp [prefixCharge]
  | cons f fs ih =>
    have h := cap f List.mem_cons_self
    have ht := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    simp only [prefixCharge,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      generation_charge_expanded] at *
    omega

def selectedGenerationBound (A R : ℕ) : ℕ :=
  let L := inputLength R
  1+L*(20*(L+1)^2+23*(L+1)+12+2*(27*L^(A+1)))

theorem selected_input_degree (A R : ℕ) {f : Factor} (h : f∈recipe A R) :
    (FactorDispatchMachine.degree f).length≤27*(inputLength R)^(A+1) := by
  cases f with
  | two | thirtySix => exact Nat.zero_le _
  | paley j =>
    rw [FactorDispatchMachine.degree,List.length_replicate]
    exact (Nat.lt_pow_self (by decide : 1<3)).le.trans (field_size_in_recipe A R h)

theorem selected_generates_prepared (A R : ℕ) (hR : 0<R) :
    ∃ n≤selectedGenerationBound A R,
      run n (start (inputLength R) (recipe A R))=
        ⟨.done,[],⟨.done,[],[],bits (inputLength R+1) (width (recipe A R)),[],[],
          MultiplicationMachine.cleanInner⟩,TensorStreamMachine.prepared (inputLength R) (recipe A R)⟩ := by
  let L := inputLength R
  have hf : width (recipe A R)<2^(L+1) :=
    ((recipe_fits A R hR).trans_lt (inputLength_bits hR).2).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨n,hn,h⟩ := generates_prepared (w := L) (recipe A R) hf
  have hlen : (recipe A R).length≤L := (recipe_length A R hR).trans (by simp [L,inputLength])
  have hc := (generation_list_cap L (27*L^(A+1)) (recipe A R)
    (fun _ hf => selected_input_degree A R hf)).trans (Nat.mul_le_mul_right _ hlen)
  refine ⟨n,?_,h⟩
  change n≤1+L*(20*(L+1)^2+23*(L+1)+12+2*(27*L^(A+1)))
  omega

end Patience.Orders.Query.TensorStreamGenerator
