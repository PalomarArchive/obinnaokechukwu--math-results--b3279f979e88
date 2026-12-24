module
public import Patience.OrdersSqrtSquareWireMachine

/-! # Decode the actual binary candidate level to a physical unary tape
A physical MSB-first bit stream doubles the current unary count by
popping each token and writing two tokens with two paid pushes. An
enabled digit writes one further token. The original binary owner
comes from a separate real restore-and-reverse scan. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeUnaryDecodeMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

inductive Phase | read | double (b : Bool) | push1 (b : Bool) | push2 (b : Bool) | digit (b : Bool) | done
deriving DecidableEq, Repr

private def code : Phase → Fin 6 × Bool
  | .read => (0,false)
  | .double b => (1,b)
  | .push1 b => (2,b)
  | .push2 b => (3,b)
  | .digit b => (4,b)
  | .done => (5,false)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  bits : Word
  count : Tape
  newCount : Tape
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.bits with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .double b,bits := bs}
  | .double b =>
    match c.count with
    | [] => {c with pc := .digit b}
    | ()::u => {c with pc := .push1 b,count := u}
  | .push1 b => {c with pc := .push2 b,newCount := ()::c.newCount}
  | .push2 b => {c with pc := .double b,newCount := ()::c.newCount}
  | .digit false => ⟨.read,c.bits,c.newCount,[]⟩
  | .digit true => ⟨.read,c.bits,()::c.newCount,[]⟩
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (i j : ℕ) (c : Config) : run (i+j) c=run j (run i c) := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem physical_double (b : Bool) (bs : Word) (a z : ℕ) :
    run (3*a+1) ⟨.double b,bs,List.replicate a (),List.replicate z ()⟩=
      ⟨.digit b,bs,[],List.replicate (2*a+z) ()⟩ := by
  induction a generalizing z with
  | zero => simp only [Nat.mul_zero,Nat.zero_add]; rfl
  | succ a ih =>
    rw [show 3*(a+1)+1=3+(3*a+1) by omega,run_add]
    change run (3*a+1) ⟨.double b,bs,List.replicate a (),List.replicate (z+1+1) ()⟩=_
    rw [ih, show 2*a+(z+1+1)=2*(a+1)+z by omega]

def update (a : ℕ) (b : Bool) : ℕ := 2*a+b.toNat

theorem physical_digit (b : Bool) (bs : Word) (a : ℕ) :
    run (3*a+3) ⟨.read,b::bs,List.replicate a (),[]⟩=
      ⟨.read,bs,List.replicate (update a b) (),[]⟩ := by
  rw [show 3*a+3=1+(3*a+1)+1 by omega,run_add,run_add]
  change run 1 (run (3*a+1) ⟨.double b,bs,List.replicate a (),List.replicate 0 ()⟩)=_
  rw [physical_double]
  cases b <;> simp only [update,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;> rfl

theorem fold_mono_init (a : ℕ) (s : Word) : a≤s.foldl update a := by
  induction s generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    change a≤bs.foldl update (update a b)
    exact (show a≤update a b by unfold update; omega).trans (ih _)

theorem fold_decode (a : ℕ) (s : Word) : s.reverse.foldl update a=a*2^s.length+value s := by
  induction s generalizing a with
  | nil => simp only [List.reverse_nil,List.foldl_nil,List.length_nil,pow_zero,Nat.mul_one,value,Nat.add_zero]
  | cons b bs ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      List.length_cons,pow_succ,update,value]
    ring

theorem physical_stream (s : Word) (a : ℕ) :
    ∃ k≤(3*(s.foldl update a)+3)*s.length+1,
      run k ⟨.read,s,List.replicate a (),[]⟩=
        ⟨.done,[],List.replicate (s.foldl update a) (),[]⟩ := by
  induction s generalizing a with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add,List.foldl_nil]
    exact ⟨1,le_rfl,rfl⟩
  | cons b s ih =>
    have hp := physical_digit b s a
    obtain ⟨i,hi,he⟩ := ih (update a b)
    let n := s.foldl update (update a b)
    have h0 : a≤n := (show a≤update a b by unfold update; omega).trans (fold_mono_init _ _)
    refine ⟨3*a+3+i,?_,by rw [run_add,hp,he]; rfl⟩
    change 3*a+3+i≤(3*n+3)*(s.length+1)+1
    rw [Nat.mul_succ]
    change i≤(3*n+3)*s.length+1 at hi
    omega

theorem physical_msb_bits {w a : ℕ} (ha : a<2^w) :
    ∃ k≤(3*a+3)*w+1, run k ⟨.read,(bits w a).reverse,[],[]⟩=⟨.done,[],List.replicate a (),[]⟩ := by
  simpa only [fold_decode,Nat.zero_mul,Nat.zero_add,value_bits ha,List.length_reverse,bits_length,
    List.replicate_zero] using physical_stream (bits w a).reverse 0

end Patience.Orders.Query.RecipeUnaryDecodeMachine

namespace Patience.Orders.Query.RecipeBinaryToUnaryMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

inductive Config
  | wire (c : SqrtSquareWireMachine.Config)
  | decode (original : Word) (c : RecipeUnaryDecodeMachine.Config)
deriving DecidableEq, Repr

abbrev Control := SqrtSquareWireMachine.Phase ⊕ RecipeUnaryDecodeMachine.Phase

def control : Config → Control
  | .wire c => .inl c.pc
  | .decode _ c => .inr c.pc

def step : Config → Config
  | .wire ⟨.done,x,[],s⟩ => .decode x ⟨.read,s,[],[]⟩
  | .wire c => .wire (SqrtSquareWireMachine.step c)
  | .decode x c => .decode x (RecipeUnaryDecodeMachine.step c)

def start (x : Word) : Config := .wire (SqrtSquareWireMachine.start x)

def result : Config → Option (Word × Tape)
  | .decode x ⟨.done,[],u,[]⟩ => some (x,u)
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem lift {C : Type} (f : C → Config) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
    (zero : ∀ x, r 0 x=x) (succ : ∀ n x, r (n+1) x=r n (s x))
    (stable : ∀ x, stop x → s x=x)
    (drive : ∀ x, ¬stop x → step (f x)=f (s x))
    (n : ℕ) (a z : C) (e : r n a=z) : Within n (f a) (f z) := by
  have still (x : C) (h : stop x) : ∀ i, r i x=x := by
    intro i
    induction i with
    | zero => exact zero _
    | succ i ih => rwa [succ,stable _ h]
  induction n generalizing a with
  | zero =>
    rw [zero] at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : stop a
    · rw [still _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · rw [succ] at e
      obtain ⟨k,hk,he⟩ := ih (s a) e
      exact ⟨k+1,by omega,by simpa only [run,drive _ h] using he⟩

theorem wire_lift (k : ℕ) (q z : SqrtSquareWireMachine.Config)
    (h : SqrtSquareWireMachine.run k q=z) : Within k (.wire q) (.wire z) := by
  let stop : SqrtSquareWireMachine.Config → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift Config.wire SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,rev,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem decode_run (k : ℕ) (x : Word) (c : RecipeUnaryDecodeMachine.Config) :
    run k (.decode x c)=.decode x (RecipeUnaryDecodeMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w a : ℕ) := 5*w+3+(3*a+3)*w+1

theorem physical_binary_to_unary {w a : ℕ} (ha : a<2^w) :
    Within (price w a) (start (bits w a)) (.decode (bits w a) ⟨.done,[],List.replicate a (),[]⟩) := by
  let x := bits w a
  have hw := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at hw
  have h0 := wire_lift _ _ _ hw
  have e : step (.wire ⟨.done,x,[],x.reverse⟩)=.decode x ⟨.read,x.reverse,[],[]⟩ := rfl
  obtain ⟨k,hk,he⟩ := RecipeUnaryDecodeMachine.physical_msb_bits ha
  have h1 : Within ((3*a+3)*w+1) (.decode x ⟨.read,x.reverse,[],[]⟩)
      (.decode x ⟨.done,[],List.replicate a (),[]⟩) := ⟨k,hk,by rw [decode_run,he]⟩
  have hc : SqrtSquareWireMachine.price w+1+((3*a+3)*w+1)=price w a := by
    unfold SqrtSquareWireMachine.price price; omega
  simpa only [hc,start,x] using join (join h0 (one e)) h1

end Patience.Orders.Query.RecipeBinaryToUnaryMachine
