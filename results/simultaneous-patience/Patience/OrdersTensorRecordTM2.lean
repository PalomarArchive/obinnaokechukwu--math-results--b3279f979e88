module
public import Patience.OrdersTensorStreamGenerator
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersStackBankDrain

/-! # Actual standard stack machine for one prepared tensor record

Read an original reverse factor record, write its current suffix
product and metadata to their physical tape, then update the actual
suffix-width accumulator by the original schoolbook multiplication.
Probes are finite-alphabet standard instructions, charged by stack calls. -/
@[expose] public section
namespace Patience.Orders.Query.TensorRecordTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := TensorStreamGenerator.Symbol
abbrev Output := TensorStreamMachine.Symbol
abbrev Mul := MultiplicationTM2.Bank
abbrev Tag := FactorDispatchMachine.Tag
inductive Bank | source | output | number (k : Mul)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .source => Source
  | .output => Output
  | .number _ => Bool
abbrev Register := MultiplicationTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | begin | readSize | putSize (b : Bool) | wordEnd | readWidth
  | emitWidth (b : Bool) | saveWidth (b : Bool) | degreeEnd | metadata
  | putTick | putTag (t : Tag)
  | mul (q : MultiplicationTM2.Phase)
  | clear | done | invalid

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def layout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨Bank.number,fun _ _ h => Bank.number.inj h⟩,fun _ => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def probe (x : Option Source) (yes no : Stmt) : Stmt :=
  .peek .source (fun _ (h : Option Source) => some (decide (h=x))) (.branch (fun r => r.getD false) yes no)

def eat (p : Phase) : Stmt := .pop .source (fun r _ => r) (jump p)
def put (x : Output) (p : Phase) : Stmt := .push .output (fun _ => x) (jump p)
def pushBit (k : Mul) (b : Bool) (p : Phase) : Stmt := .push (.number k) (fun _ => b) (jump p)

def machine : Phase → Stmt
  | .begin => probe none (jump .done) (probe (some .beginFactor) (eat .readSize) (jump .invalid))
  | .readSize => probe (some (.sizeBit false)) (eat (.putSize false))
      (probe (some (.sizeBit true)) (eat (.putSize true)) (probe (some .sizeEnd) (eat .wordEnd) (jump .invalid)))
  | .putSize b => pushBit .factor b .readSize
  | .wordEnd => put .wordEnd .readWidth
  | .readWidth => .pop (.number .accumulator) (fun _ b => b) (.goto (fun
      | none => .degreeEnd
      | some b => .emitWidth b))
  | .emitWidth b => put (.digit b) (.saveWidth b)
  | .saveWidth b => pushBit .multiplier b .readWidth
  | .degreeEnd => put .degreeEnd .metadata
  | .metadata => probe (some .tick) (eat .putTick)
      (probe (some (.tag (.fixed .two))) (eat (.putTag (.fixed .two)))
        (probe (some (.tag (.fixed .thirtySix))) (eat (.putTag (.fixed .thirtySix)))
          (probe (some (.tag .paley)) (eat (.putTag .paley)) (jump .invalid))))
  | .putTick => put .tick .metadata
  | .putTag t => put (.tag t) (.mul (.initRead,.done))
  | .mul q => relocate layout Phase.mul (fun _ => .clear) (MultiplicationTM2.machine q)
  | .clear => StackBankDrain.loop (.number .factor) .clear .begin
  | .done | .invalid => .halt

def bank (s : List Source) (o : List Output) (m : MultiplicationTM2.Bank → List Bool) : Stacks
  | .source => s
  | .output => o
  | .number k => m k

def numeric (x y z : List Bool) : MultiplicationTM2.Bank → List Bool
  | .multiplier => x | .factor => y | .accumulator => z | _ => []

def frame (s : List Source) (o : List Output) (x y z : List Bool) : Stacks :=
  bank s o (numeric x y z)
def cfg (p : Phase) (v : Register) (s : Stacks) : Cfg := ⟨some p,v,s⟩
def initial (s : List Source) (o : List Output) (x : List Bool) (v : Register) : Cfg :=
  cfg .begin v (frame s o [] [] x)

theorem stack_calls (q : Phase) : stackCalls (machine q)≤5 := by
  cases q with
  | mul q => rw [machine,relocate_calls]; exact (MultiplicationTM2.stack_calls q).trans (by decide)
  | clear => rw [machine,StackBankDrain.stack_calls];decide
  | putTag t => cases t with
    | fixed q => cases q <;> decide
    | paley => decide
  | _ => decide +revert

private theorem view (s : Stacks) (k : Mul) : project layout s k=s (.number k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem source_update (s s' : List Source) (o : List Output) (x y z : List Bool) :
    update (frame s o x y z) Bank.source s'=frame s' o x y z := by
  funext k
  cases k <;> rfl
private theorem output_update (s : List Source) (o o' : List Output) (x y z : List Bool) :
    update (frame s o x y z) Bank.output o'=frame s o' x y z := by
  funext k
  cases k <;> rfl
private theorem factor_update (s : List Source) (o : List Output) (x y y' z : List Bool) :
    update (frame s o x y z) (Bank.number .factor) y'=frame s o x y' z := by
  funext k
  rcases k with _|_|k
  · rfl
  · rfl
  · cases k <;> rfl
private theorem acc_update (s : List Source) (o : List Output) (x y z z' : List Bool) :
    update (frame s o x y z) (Bank.number .accumulator) z'=frame s o x y z' := by
  funext k
  rcases k with _|_|k
  · rfl
  · rfl
  · cases k <;> rfl
private theorem mul_update (s : List Source) (o : List Output) (x x' y z : List Bool) :
    update (frame s o x y z) (Bank.number .multiplier) x'=frame s o x' y z := by
  funext k
  rcases k with _|_|k
  · rfl
  · rfl
  · cases k <;> rfl

def Within (n : ℕ) (p : Phase) (s : Stacks) (q : Phase) (t : Stacks) : Prop :=
  ∀ v, ∃ r, Ticks (TM2.step machine) n (cfg p v s) (cfg q r t)

theorem join {n k : ℕ} {p q r : Phase} {s t u : Stacks}
    (h : Within n p s q t) (g : Within k q t r u) : Within (n+k) p s r u := by
  intro v
  obtain ⟨a,A⟩ := h v
  obtain ⟨b,B⟩ := g a
  exact ⟨b,ticks_join A B⟩

private theorem begin_step (s : List Source) (o : List Output) (z : List Bool) :
    Within 1 .begin (frame (.beginFactor::s) o [] [] z) .readSize (frame s o [] [] z) := by
  intro v; refine ⟨some true,ticks_one ?_⟩
  change some (cfg .readSize (some true) (update (frame (.beginFactor::s) o [] [] z) Bank.source s))=_
  rw [source_update]

private theorem size_bit (b : Bool) (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 2 .readSize (frame (.sizeBit b::s) o x y z) .readSize (frame s o x (b::y) z) := by
  intro v
  have h : Ticks (TM2.step machine) 1 (cfg .readSize v (frame (.sizeBit b::s) o x y z))
      (cfg (.putSize b) (some true) (frame s o x y z)) := by
    apply ticks_one
    cases b <;> (
      change some (cfg (.putSize _) (some true) (update (frame (.sizeBit _::s) o x y z) Bank.source s))=_
      rw [source_update])
  have p : Ticks (TM2.step machine) 1 (cfg (.putSize b) (some true) (frame s o x y z))
      (cfg .readSize (some true) (frame s o x (b::y) z)) := by
    apply ticks_one
    change some (cfg .readSize (some true) (update (frame s o x y z) (Bank.number .factor) (b::y)))=_
    rw [factor_update]
  exact ⟨some true,ticks_join h p⟩

private theorem size_end (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 1 .readSize (frame (.sizeEnd::s) o x y z) .wordEnd (frame s o x y z) := by
  intro v; refine ⟨some true,ticks_one ?_⟩
  change some (cfg .wordEnd (some true) (update (frame (.sizeEnd::s) o x y z) Bank.source s))=_
  rw [source_update]

theorem read_size (xs : List Bool) (s : List Source) (o : List Output) (x y z : List Bool) :
    Within (2*xs.length+1) .readSize (frame (xs.map .sizeBit++ .sizeEnd::s) o x y z)
      .wordEnd (frame s o x (xs.reverse++y) z) := by
  induction xs generalizing y with
  | nil => exact size_end s o x y z
  | cons b xs ih =>
    have h := join (size_bit b (xs.map .sizeBit++ .sizeEnd::s) o x y z) (ih (b::y))
    simpa only [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,show 2+ (2*xs.length+1)=2*(xs.length+1)+1 by omega] using h

private theorem word_end (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 1 .wordEnd (frame s o x y z) .readWidth (frame s (.wordEnd::o) x y z) := by
  intro v; refine ⟨v,ticks_one ?_⟩
  change some (cfg .readWidth v (update (frame s o x y z) Bank.output (.wordEnd::o)))=_
  rw [output_update]

private theorem width_bit (b : Bool) (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 3 .readWidth (frame s o x y (b::z)) .readWidth (frame s (.digit b::o) (b::x) y z) := by
  intro v
  have A : Ticks (TM2.step machine) 1 (cfg .readWidth v (frame s o x y (b::z)))
      (cfg (.emitWidth b) (some b) (frame s o x y z)) := by
    apply ticks_one
    change some (cfg (.emitWidth b) (some b) (update (frame s o x y (b::z)) (Bank.number .accumulator) z))=_
    rw [acc_update]
  have B : Ticks (TM2.step machine) 1 (cfg (.emitWidth b) (some b) (frame s o x y z))
      (cfg (.saveWidth b) (some b) (frame s (.digit b::o) x y z)) := by
    apply ticks_one
    change some (cfg (.saveWidth b) (some b) (update (frame s o x y z) Bank.output (.digit b::o)))=_
    rw [output_update]
  have C : Ticks (TM2.step machine) 1 (cfg (.saveWidth b) (some b) (frame s (.digit b::o) x y z))
      (cfg .readWidth (some b) (frame s (.digit b::o) (b::x) y z)) := by
    apply ticks_one
    change some (cfg .readWidth (some b) (update (frame s (.digit b::o) x y z) (Bank.number .multiplier) (b::x)))=_
    rw [mul_update]
  exact ⟨some b,ticks_join (ticks_join A B) C⟩

private theorem width_nil (s : List Source) (o : List Output) (x y : List Bool) :
    Within 1 .readWidth (frame s o x y []) .degreeEnd (frame s o x y []) := by
  intro v; refine ⟨none,ticks_one ?_⟩
  change some (cfg .degreeEnd none (update (frame s o x y []) (Bank.number .accumulator) []))=_
  rw [acc_update]

theorem read_width (s : List Source) (o : List Output) (x y z : List Bool) :
    Within (3*z.length+1) .readWidth (frame s o x y z)
      .degreeEnd (frame s (z.reverse.map .digit++o) (z.reverse++x) y []) := by
  induction z generalizing o x with
  | nil => exact width_nil s o x y
  | cons b z ih =>
    have h := join (width_bit b s o x y z) (ih (.digit b::o) (b::x))
    simpa only [List.length_cons,List.reverse_cons,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append,show 3+ (3*z.length+1)=3*(z.length+1)+1 by omega] using h

private theorem degree_end (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 1 .degreeEnd (frame s o x y z) .metadata (frame s (.degreeEnd::o) x y z) := by
  intro v; refine ⟨v,ticks_one ?_⟩
  change some (cfg .metadata v (update (frame s o x y z) Bank.output (.degreeEnd::o)))=_
  rw [output_update]

private theorem degree_tick (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 2 .metadata (frame (.tick::s) o x y z) .metadata (frame s (.tick::o) x y z) := by
  intro v
  have A : Ticks (TM2.step machine) 1 (cfg .metadata v (frame (.tick::s) o x y z))
      (cfg .putTick (some true) (frame s o x y z)) := by
    apply ticks_one
    change some (cfg .putTick (some true) (update (frame (.tick::s) o x y z) Bank.source s))=_
    rw [source_update]
  have B : Ticks (TM2.step machine) 1 (cfg .putTick (some true) (frame s o x y z))
      (cfg .metadata (some true) (frame s (.tick::o) x y z)) := by
    apply ticks_one
    change some (cfg .metadata (some true) (update (frame s o x y z) Bank.output (.tick::o)))=_
    rw [output_update]
  exact ⟨some true,ticks_join A B⟩

private theorem tag_end (t : Tag) (s : List Source) (o : List Output) (x y z : List Bool) :
    Within 2 .metadata (frame (.tag t::s) o x y z) (.mul (.initRead,.done))
      (frame s (.tag t::o) x y z) := by
  intro v
  have A : Ticks (TM2.step machine) 1 (cfg .metadata v (frame (.tag t::s) o x y z))
      (cfg (.putTag t) (some true) (frame s o x y z)) := by
    apply ticks_one
    match t with
    | .fixed a =>
      cases a <;> (
        change some (cfg (.putTag _) (some true) (update (frame (.tag _::s) o x y z) Bank.source s))=_
        rw [source_update])
    | .paley =>
      change some (cfg (.putTag .paley) (some true) (update (frame (.tag .paley::s) o x y z) Bank.source s))=_
      rw [source_update]
  have B : Ticks (TM2.step machine) 1 (cfg (.putTag t) (some true) (frame s o x y z))
      (cfg (.mul (.initRead,.done)) (some true) (frame s (.tag t::o) x y z)) := by
    apply ticks_one
    change some (cfg (.mul (.initRead,.done)) (some true) (update (frame s o x y z) Bank.output (.tag t::o)))=_
    rw [output_update]
  exact ⟨some true,ticks_join A B⟩

theorem read_metadata (n : ℕ) (t : Tag) (s : List Source) (o : List Output) (x y z : List Bool) :
    Within (2*n+2) .metadata (frame (List.replicate n .tick++ .tag t::s) o x y z)
      (.mul (.initRead,.done)) (frame s (.tag t::List.replicate n .tick++o) x y z) := by
  induction n generalizing o with
  | zero => exact tag_end t s o x y z
  | succ n ih =>
    have h := join (degree_tick (List.replicate n .tick++ .tag t::s) o x y z) (ih (.tick::o))
    have eo : List.replicate n TensorStreamMachine.Symbol.tick++ .tick::o=
        List.replicate (n+1) .tick++o := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    have ei : List.replicate (n+1) TensorStreamGenerator.Symbol.tick++ .tag t::s=
        .tick::(List.replicate n .tick++ .tag t::s) := by rw [List.replicate_succ,List.cons_append]
    rw [ei]
    simpa only [List.cons_append,eo,show 2+(2*n+2)=2*(n+1)+2 by omega] using h

def price (w : ℕ) (f : Factor) := TensorStreamGenerator.generationCharge w f+1

theorem encoded_record {w n : ℕ} (f : Factor) (h : size f*n<2^(w+1)) (hn : 0<n)
    (s : List Source) (o : List Output) (v : Register) :
    ∃ k≤price w f, ∃ r, Ticks (TM2.step machine) k
      (initial (TensorStreamGenerator.inputRecord w f++s) o (bits (w+1) n) v)
      (initial s (TensorStreamMachine.record f (bits (w+1) n)++o) (bits (w+1) (size f*n)) r) := by
  let X := bits (w+1) n
  let Y := bits (w+1) (size f)
  let deg := (FactorDispatchMachine.degree f).length
  let T := FactorDispatchMachine.tag f
  let rem := List.replicate deg TensorStreamGenerator.Symbol.tick++ .tag T::s
  let pre := X.reverse.map TensorStreamMachine.Symbol.digit++ .wordEnd::o
  let OUT := TensorStreamMachine.record f X++o
  let Z := bits (w+1) (size f*n)
  have A := begin_step (Y.reverse.map .sizeBit++ .sizeEnd::rem) o X
  have B := read_size Y.reverse rem o [] [] X
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Y,bits_length] at B
  have C := word_end rem o [] Y X
  have D := read_width rem (.wordEnd::o) [] Y X
  simp only [X,bits_length,List.append_nil] at D
  have E := degree_end rem pre X.reverse Y []
  have F := read_metadata deg T s (.degreeEnd::pre) X.reverse Y []
  have EF : .tag T::List.replicate deg TensorStreamMachine.Symbol.tick++(.degreeEnd::pre)=OUT := by
    simpa only [List.cons_append,List.append_assoc] using TensorStreamGenerator.emitted_record f X o
  rw [EF] at F
  have W := join (join (join (join (join A B) C) D) E) F
  obtain ⟨v',P⟩ := W v
  have src : TensorStreamGenerator.inputRecord w f++s=
    .beginFactor::(Y.reverse.map .sizeBit++ .sizeEnd::rem) := by
    simp only [TensorStreamGenerator.inputRecord,TensorStreamGenerator.metadata,Y,rem,deg,T,List.cons_append,List.append_assoc,List.nil_append]
  change Ticks _ _ (initial (.beginFactor::(Y.reverse.map .sizeBit++ .sizeEnd::rem)) o X v) _ at P
  rw [←src] at P
  have hn' : n<2^(w+1) := (Nat.le_mul_of_pos_left n (size_pos f)).trans_lt h
  have hf : size f<2^(w+1) := (Nat.le_mul_of_pos_right _ hn).trans_lt h
  have hh : n*size f<2^(w+1) := by rwa [Nat.mul_comm]
  obtain ⟨i,hi,r,I⟩ := MultiplicationTM2.encoded_product (w+1) n (size f) hn' hf hh v'
  rw [Nat.mul_comm n (size f)] at I
  have R0 : Related layout Phase.mul (fun _ => .clear)
      (MultiplicationTM2.active (MultiplicationMachine.start X.reverse Y) v')
      (cfg (.mul (.initRead,.done)) v' (frame s OUT X.reverse Y [])) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;rw [view]
    cases j with
    | inner j => cases j <;> rfl
    | _ => rfl
  obtain ⟨f,F,FP,FF⟩ := halt_to_next layout Phase.mul (fun _ => .clear)
    MultiplicationTM2.machine machine (fun _ => rfl) I R0
  have fEq : f=frame s OUT [] Y Z := by
    funext j
    rcases j with _|_|j
    · exact FF _ (by intro j h;cases h)
    · exact FF _ (by intro j h;cases h)
    · have q := congrFun FP j
      rw [view] at q
      cases j with
      | inner j => cases j <;> exact q
      | _ => exact q
  rw [fEq] at F
  have Q := StackBankDrain.full_frame machine (.number .factor) .clear .begin rfl
    (s := frame s OUT [] Y Z) (f := frame s OUT [] [] Z) r rfl (by
      intro j h
      rcases j with _|_|j
      · rfl
      · rfl
      · cases j <;> first | exact False.elim (h rfl) | rfl)
  have hLen : ((frame s OUT [] Y Z) (.number .factor)).length=w+1 := bits_length _ _
  rw [hLen] at Q
  change Ticks _ (w+1+1) (cfg .clear r (frame s OUT [] Y Z)) (initial s OUT Z none) at Q
  have path := ticks_join (ticks_join P F) Q
  refine ⟨_,?_,none,path⟩
  rw [price,TensorStreamGenerator.generation_charge_expanded]
  omega

theorem encoded_prefix {w : ℕ} (fs : List Factor) (h : width fs<2^(w+1))
    (rest : List Source) (v : Register) :
    ∃ k≤TensorStreamGenerator.prefixCharge w fs+fs.length, ∃ r,
      Ticks (TM2.step machine) k
        (initial (TensorStreamGenerator.input w fs++rest) [] (bits (w+1) 1) v)
        (initial rest (TensorStreamMachine.prepared w fs) (bits (w+1) (width fs)) r) := by
  induction fs generalizing rest v with
  | nil => exact ⟨0,by simp,v,.nil _⟩
  | cons f fs ih =>
    have hTail : width fs<2^(w+1) := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt h
    obtain ⟨i,hi,r,I⟩ := ih hTail (TensorStreamGenerator.inputRecord w f++rest) v
    obtain ⟨j,hj,z,J⟩ := encoded_record f h (width_pos fs) rest (TensorStreamMachine.prepared w fs) r
    have p := ticks_join I J
    unfold price at hj
    have hb : i+j≤TensorStreamGenerator.prefixCharge w (f::fs)+(f::fs).length := by
      simp only [TensorStreamGenerator.prefixCharge,List.map_cons,List.sum_cons,List.length_cons] at hi ⊢
      omega
    exact ⟨i+j,hb,z,by simpa only [TensorStreamGenerator.input,TensorStreamMachine.prepared,List.append_assoc,width] using p⟩

theorem encoded_generate {w : ℕ} (fs : List Factor) (h : width fs<2^(w+1)) (v : Register) :
    ∃ k≤TensorStreamGenerator.prefixCharge w fs+fs.length+2, ∃ r,
      Ticks (TM2.step machine) k
        (initial (TensorStreamGenerator.input w fs) [] (bits (w+1) 1) v)
        ⟨none,r,frame [] (TensorStreamMachine.prepared w fs) [] [] (bits (w+1) (width fs))⟩ := by
  let out := TensorStreamMachine.prepared w fs
  let acc := bits (w+1) (width fs)
  obtain ⟨i,hi,r,I⟩ := encoded_prefix fs h [] v
  rw [List.append_nil] at I
  have p : Ticks (TM2.step machine) 1 (initial [] out acc r)
      (cfg .done (some true) (frame [] out [] [] acc)) := ticks_one rfl
  have q : Ticks (TM2.step machine) 1 (cfg .done (some true) (frame [] out [] [] acc))
      ⟨none,some true,frame [] out [] [] acc⟩ := ticks_one rfl
  exact ⟨_,by omega,some true,ticks_join (ticks_join I p) q⟩

instance phaseFinite : Finite Phase := by
  let code : Phase → Fin 15 × Bool × Option Tag × Option MultiplicationTM2.Phase
    | .begin => (0,false,none,none)
    | .readSize => (1,false,none,none)
    | .putSize b => (2,b,none,none)
    | .wordEnd => (3,false,none,none)
    | .readWidth => (4,false,none,none)
    | .emitWidth b => (5,b,none,none)
    | .saveWidth b => (6,b,none,none)
    | .degreeEnd => (7,false,none,none)
    | .metadata => (8,false,none,none)
    | .putTick => (9,false,none,none)
    | .putTag t => (10,false,some t,none)
    | .mul q => (11,false,none,some q)
    | .clear => (12,false,none,none)
    | .done => (13,false,none,none)
    | .invalid => (14,false,none,none)
  exact Finite.of_injective code (by intro x y h;cases x <;> cases y <;> simp_all [code,Prod.ext_iff])

noncomputable instance bankSymbols (k : Bank) : Fintype (Alphabet k) := by
  cases k with
  | source => exact Fintype.ofFinite Source
  | output => exact Fintype.ofFinite Output
  | number => exact inferInstanceAs (Fintype Bool)


end Patience.Orders.Query.TensorRecordTM2
