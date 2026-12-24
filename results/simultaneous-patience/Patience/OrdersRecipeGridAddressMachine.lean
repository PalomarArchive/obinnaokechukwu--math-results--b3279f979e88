module
public import Patience.OrdersRecipeLabelBranchesMachine
public import Patience.OrdersTensorRemainder
public import Patience.OrdersDivisionMachineInput

/-! # Exact physical grid pairAddress from same-width input words
The divider reads a reversed dividend and widened divisor. Both formats are
built physically from the supplied canonical words; after the division the
same physical high-zero trim restores the divisor and canonical remainder. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGridAddressMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Transfer := TensorRemainderMachine.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Divider := DivisionMachine.Config

structure Output where
  offset : Word
  order : Word
  row : Word
  group : Word
deriving DecidableEq, Repr

inductive Config
  | wire (d : Word) (c : Wire)
  | widen (x rev : Word) (c : Transfer)
  | divide (x : Word) (c : Divider)
  | trimRemainder (x d q : Word) (c : Transfer)
  | trimOrder (x q r : Word) (c : Transfer)
  | done (r : Output)
deriving DecidableEq, Repr

abbrev Control := SqrtSquareWireMachine.Phase ⊕
  ((Fin 3 × TensorRemainderMachine.Phase) ⊕
    ((DivisionMachine.Phase × ConditionalMachine.Control) ⊕ Unit))

def control : Config → Control
  | .wire _ c => .inl c.pc
  | .widen _ _ c => .inr (.inl (0,c.phase))
  | .trimRemainder _ _ _ c => .inr (.inl (1,c.phase))
  | .trimOrder _ _ _ c => .inr (.inl (2,c.phase))
  | .divide _ c => .inr (.inr (.inl (c.pc,c.sub.pc)))
  | .done _ => .inr (.inr (.inr ()))

def step : Config → Config
  | .wire d ⟨.done,x,[],rev⟩ => .widen x rev ⟨.read,d,[]⟩
  | .wire d c => .wire d (SqrtSquareWireMachine.step c)
  | .widen x v ⟨.trim,[],t⟩ => .widen x v ⟨.restore,[false],t⟩
  | .widen x v ⟨.done,d,[]⟩ => .divide x (DivisionMachine.start v d)
  | .widen x v c => .widen x v (TensorRemainderMachine.step c)
  | .divide x ⟨.done,[],d,q,r,[],[],⟨.done,[],[],[],[]⟩⟩ =>
      .trimRemainder x d q ⟨.read,r,[]⟩
  | .divide x c => .divide x (DivisionMachine.step c)
  | .trimRemainder x d q ⟨.done,r,[]⟩ => .trimOrder x q r ⟨.read,d,[]⟩
  | .trimRemainder x d q c => .trimRemainder x d q (TensorRemainderMachine.step c)
  | .trimOrder x q r ⟨.done,d,[]⟩ => .done ⟨x,d,q,r⟩
  | .trimOrder x q r c => .trimOrder x q r (TensorRemainderMachine.step c)
  | z => z

def start (x d : Word) : Config := .wire d (SqrtSquareWireMachine.start x)

def result : Config → Option Output
  | .done r => some r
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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem wire_lift (d : Word) (n : ℕ) (a z : Wire)
    (h : SqrtSquareWireMachine.run n a=z) : Within n (.wire d a) (.wire d z) := by
  refine lift (.wire d) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    (fun c => ∃ x v, c=⟨.done,x,[],v⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨x,v,rfl⟩; rfl
  · intro c hc
    rcases c with ⟨p,x,s,v⟩
    cases p <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

def widenStep : Transfer → Transfer
  | c@⟨.trim,[],_⟩ => c
  | c => TensorRemainderMachine.step c

def widenRun : ℕ → Transfer → Transfer
  | 0,c => c
  | n+1,c => widenRun n (widenStep c)

theorem widenRun_add (m n : ℕ) (c : Transfer) : widenRun (m+n) c=widenRun n (widenRun m c) := by
  induction m generalizing c with
  | zero => simp [widenRun]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem widen_scan (x t : Word) :
    widenRun (2*x.length+1) ⟨.read,x,t⟩=⟨.trim,[],x.reverse++t⟩ := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1=2+(2*x.length+1) by omega,widenRun_add]
    change widenRun (2*x.length+1) ⟨.read,x,b::t⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem widen_restore (x t : Word) :
    widenRun (2*t.length+1) ⟨.restore,x,t⟩=⟨.done,t.reverse++x,[]⟩ := by
  induction t generalizing x with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1=2+(2*t.length+1) by omega,widenRun_add]
    change widenRun (2*t.length+1) ⟨.restore,b::x,t⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem widen_lift (x v : Word) (n : ℕ) (a z : Transfer)
    (h : widenRun n a=z) : Within n (.widen x v a) (.widen x v z) := by
  refine lift (.widen x v) widenRun widenStep
    (fun c => (∃ t, c=⟨.trim,[],t⟩) ∨ ∃ d, c=⟨.done,d,[]⟩)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c (⟨t,rfl⟩|⟨d,rfl⟩) <;> rfl
  · intro c hc
    rcases c with ⟨p,a,b⟩
    cases p <;> try rfl
    · cases a <;> first | rfl | exact False.elim (hc (.inl ⟨_,rfl⟩))
    · cases b <;> first | rfl | exact False.elim (hc (.inr ⟨_,rfl⟩))

theorem divide_lift (x : Word) (n : ℕ) (a z : Divider)
    (h : DivisionMachine.run n a=z) : Within n (.divide x a) (.divide x z) := by
  refine lift (.divide x) DivisionMachine.run DivisionMachine.step
    (fun c => ∃ d q r, c=⟨.done,[],d,q,r,[],[],DivisionMachine.cleanInner⟩)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨d,q,r,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨p,s,d,q,r,u,v,sub⟩
    cases p <;> try rfl
    rcases sub with ⟨pc,i,a,b,o⟩
    cases s <;> cases u <;> cases v <;> try rfl
    cases pc <;> try rfl
    cases i <;> cases a <;> cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem trim_lift (f : Transfer → Config)
    (drive : ∀ c, (¬∃ d, c=⟨.done,d,[]⟩) → step (f c)=f (TensorRemainderMachine.step c))
    (n : ℕ) (a z : Transfer) (h : TensorRemainderMachine.run n a=z) : Within n (f a) (f z) :=
  lift f TensorRemainderMachine.run TensorRemainderMachine.step
    (fun c => ∃ d, c=⟨.done,d,[]⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨d,rfl⟩;rfl) drive n a z h

def price (w : ℕ) : ℕ := 22*w^2+59*w+28

theorem physical_grid {w s d : ℕ} (hs : s<2^w) (hd0 : 0<d) (hd : d<2^w) :
    Within (price w) (start (bits w s) (bits w d))
      (.done ⟨bits w s,bits w d,bits w (s/d),bits w (s%d)⟩) := by
  let x := bits w s
  let ds := bits w d
  let dw := bits (w+1) d
  let q := bits w (s/d)
  let rw := bits (w+1) (s%d)
  let r := bits w (s%d)
  have sx := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at sx
  have H0 := wire_lift ds _ _ _ sx
  have E0 : step (.wire ds ⟨.done,x,[],x.reverse⟩)=.widen x x.reverse ⟨.read,ds,[]⟩ := rfl
  have tr := widen_scan ds []
  simp only [ds,bits_length,List.append_nil] at tr
  have H1 := widen_lift x x.reverse _ _ _ tr
  have E1 : step (.widen x x.reverse ⟨.trim,[],ds.reverse⟩)=
      .widen x x.reverse ⟨.restore,[false],ds.reverse⟩ := rfl
  have tr' := widen_restore [false] ds.reverse
  simp only [ds,bits_length,List.length_reverse,List.reverse_reverse,← TensorRemainderMachine.bits_high_zero hd] at tr'
  have H2 := widen_lift x x.reverse _ _ _ tr'
  have E2 : step (.widen x x.reverse ⟨.done,dw,[]⟩)=.divide x (DivisionMachine.start x.reverse dw) := rfl
  have dy := DivisionMachine.quotient_remainder_input_correct w d hd0 hd x
  rw [show x.length=w from bits_length ..,value_bits hs] at dy
  have H3 := divide_lift x _ _ _ dy
  have E3 : step (.divide x ⟨.done,[],dw,q,rw,[],[],DivisionMachine.cleanInner⟩)=
      .trimRemainder x dw q ⟨.read,rw,[]⟩ := rfl
  have hm : s%d<2^w := (Nat.mod_lt s hd0).trans hd
  have H4 := trim_lift (.trimRemainder x dw q) (by
    intro c hc; rcases c with ⟨p,a,b⟩; cases p <;> try rfl
    cases b <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    _ _ _ (TensorRemainderMachine.canonical_input hm)
  have E4 : step (.trimRemainder x dw q ⟨.done,r,[]⟩)=.trimOrder x q r ⟨.read,dw,[]⟩ := rfl
  have H5 := trim_lift (.trimOrder x q r) (by
    intro c hc; rcases c with ⟨p,a,b⟩; cases p <;> try rfl
    cases b <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    _ _ _ (TensorRemainderMachine.canonical_input hd)
  have E5 : step (.trimOrder x q r ⟨.done,ds,[]⟩)=.done ⟨x,ds,q,r⟩ := rfl
  have H := join (join (join (join (join (join (join (join (join (join (join H0 (one E0)) H1) (one E1))
    H2) (one E2)) H3) (one E3)) H4) (one E4)) H5) (one E5)
  refine widen ?_ H
  rw [DivisionMachine.sameWidth_price]
  unfold price SqrtSquareWireMachine.price TensorRemainderMachine.price
  omega

theorem physical_pairAddress {w s d : ℕ} (hs : s<2^w) (hd0 : 0<d) (hd : d<2^w) :
    ∃ k≤price w,
      result (run k (start (bits w s) (bits w d))) =
        some ⟨bits w s,bits w d,bits w (pairAddress w s d).1.1,bits w (pairAddress w s d).1.2⟩ := by
  obtain ⟨k,hk,e⟩ := physical_grid hs hd0 hd
  exact ⟨k,hk,by rw [e,pairAddress_spec hs hd0 hd];rfl⟩

end Patience.Orders.Query.RecipeGridAddressMachine
