module
public import Patience.OrdersCapArithmeticMachine

/-! # Actual source logRun from a fixed-width physical division frame
The repeated source quotient is computed by the checked long divider.
The source comparison of zero with the quotient is executed on real
banks; a nonzero result charges one actual increment. Old dividend,
remainder, old count and increment literal are physically popped.
-/
@[expose] public section
namespace Patience.Orders.Query.RecipeLogMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Div := DivisionMachine.Config
abbrev Compare := PreservedCompareMachine.Config
abbrev Op := CapArithmeticMachine.Config

structure Frame where
  todo : List Unit
  divisor : Word
  zero : Word
  count : Word
deriving DecidableEq, Repr

inductive Config
  | ready (f : Frame) (dividend : Word)
  | wire (f : Frame) (c : Wire)
  | divide (todo : List Unit) (zero count old : Word) (c : Div)
  | clearOld (f : Frame) (q rem old : Word)
  | clearRem (f : Frame) (q rem : Word)
  | compare (todo : List Unit) (divisor count : Word) (c : Compare)
  | increment (todo : List Unit) (divisor zero quotient : Word) (c : Op)
  | clearCount (f : Frame) (q one old : Word)
  | clearOne (f : Frame) (q one : Word)
  | done (f : Frame) (last : Word)
deriving DecidableEq, Repr

abbrev Control := SqrtSquareWireMachine.Phase ⊕
  ((DivisionMachine.Phase × ConditionalMachine.Control) ⊕
  (PreservedCompareMachine.Phase ⊕ (CapArithmeticMachine.Control ⊕ Fin 6)))

def control : Config → Control
  | .wire _ c => .inl c.pc
  | .divide _ _ _ _ c => .inr (.inl (c.pc,c.sub.pc))
  | .compare _ _ _ c => .inr (.inr (.inl c.pc))
  | .increment _ _ _ _ c => .inr (.inr (.inr (.inl (CapArithmeticMachine.control c))))
  | .ready .. => .inr (.inr (.inr (.inr 0)))
  | .clearOld .. => .inr (.inr (.inr (.inr 1)))
  | .clearRem .. => .inr (.inr (.inr (.inr 2)))
  | .clearCount .. => .inr (.inr (.inr (.inr 3)))
  | .clearOne .. => .inr (.inr (.inr (.inr 4)))
  | .done .. => .inr (.inr (.inr (.inr 5)))

def step : Config → Config
  | .ready f x =>
    match f.todo with
    | [] => .done f x
    | _::ts => .wire {f with todo := ts} (SqrtSquareWireMachine.start x)
  | .wire f c =>
    match c with
    | ⟨.done,x,[],rev⟩ => .divide f.todo f.zero f.count x (DivisionMachine.start rev f.divisor)
    | _ => .wire f (SqrtSquareWireMachine.step c)
  | .divide todo zero count old c =>
    match c with
    | ⟨.done,[],d,q,r,[],[],⟨.done,[],[],[],[]⟩⟩ => .clearOld ⟨todo,d,zero,count⟩ q r old
    | _ => .divide todo zero count old (DivisionMachine.step c)
  | .clearOld f q rem old =>
    match old with
    | [] => .clearRem f q rem
    | _::xs => .clearOld f q rem xs
  | .clearRem f q rem =>
    match rem with
    | [] => .compare f.todo f.divisor f.count (PreservedCompareMachine.start f.zero q)
    | _::xs => .clearRem f q xs
  | .compare todo d acc c =>
    match c with
    | ⟨.done b,zero,q,[],[]⟩ =>
      if b then .done ⟨todo,d,zero,acc⟩ q
      else .increment todo d zero q (CapArithmeticMachine.start .add1 acc)
    | _ => .compare todo d acc (PreservedCompareMachine.step c)
  | .increment todo d zero q c =>
    match c with
    | .done ⟨old,one,[],[],out⟩ => .clearCount ⟨todo,d,zero,out⟩ q one old
    | _ => .increment todo d zero q (CapArithmeticMachine.step c)
  | .clearCount f q one old =>
    match old with
    | [] => .clearOne f q one
    | _::xs => .clearCount f q one xs
  | .clearOne f q one =>
    match one with
    | [] => .ready f q
    | _::xs => .clearOne f q xs
  | .done f q => .done f q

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

theorem wire_lift (f : Frame) (n : ℕ) (x y : Wire)
    (h : SqrtSquareWireMachine.run n x=y) : Within n (.wire f x) (.wire f y) := by
  refine lift (.wire f) SqrtSquareWireMachine.run SqrtSquareWireMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    simp only [SqrtSquareWireMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,x,s,r⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem divide_lift (ts : List Unit) (z a old : Word) (n : ℕ) (x y : Div)
    (h : DivisionMachine.run n x=y) : Within n (.divide ts z a old x) (.divide ts z a old y) := by
  refine lift (.divide ts z a old) DivisionMachine.run DivisionMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    simp only [DivisionMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,d,q,r,s,p,sub⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem compare_lift (ts : List Unit) (d a : Word) (n : ℕ) (x y : Compare)
    (h : PreservedCompareMachine.run n x=y) : Within n (.compare ts d a x) (.compare ts d a y) := by
  refine lift (.compare ts d a) PreservedCompareMachine.run PreservedCompareMachine.step (fun c => ∃ b, c.pc=.done b)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    obtain ⟨b,e⟩ := h
    simp only [PreservedCompareMachine.step,e]
  · intro c hc
    rcases c with ⟨pc,x,y,s,t⟩
    cases pc <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem increment_lift (ts : List Unit) (d z q : Word) (n : ℕ) (x y : Op)
    (h : CapArithmeticMachine.run n x=y) : Within n (.increment ts d z q x) (.increment ts d z q y) := by
  refine lift (.increment ts d z q) CapArithmeticMachine.run CapArithmeticMachine.step (fun c => ∃ r, c=.done r)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    obtain ⟨p,e⟩ := h
    subst c
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem clear_old (f : Frame) (q rem old : Word) :
    run (old.length+1) (.clearOld f q rem old)=.clearRem f q rem := by
  induction old with
  | nil => rfl
  | cons x xs ih => exact ih

theorem clear_rem (f : Frame) (q rem : Word) :
    run (rem.length+1) (.clearRem f q rem)=
      .compare f.todo f.divisor f.count (PreservedCompareMachine.start f.zero q) := by
  induction rem with
  | nil => rfl
  | cons r rs ih => exact ih

theorem clear_count (f : Frame) (q one old : Word) :
    run (old.length+1) (.clearCount f q one old)=.clearOne f q one := by
  induction old with
  | nil => rfl
  | cons b bs ih => exact ih

theorem clear_one (f : Frame) (q one : Word) :
    run (one.length+1) (.clearOne f q one)=.ready f q := by
  induction one with
  | nil => rfl
  | cons b bs ih => exact ih

def frame (w b a : ℕ) (todo : List Unit) : Frame :=
  ⟨todo,bits (w+1) b,bits w 0,bits w a⟩

theorem quotient_and_test {w b n : ℕ} (hb : 2≤b) (hbw : b<2^w) (hn : n<2^w)
    (a : ℕ) (ts : List Unit) :
    Within (22*w^2+57*w+19) (.ready (frame w b a (()::ts)) (bits w n))
      (.compare ts (bits (w+1) b) (bits w a)
        ⟨.done (decide (n/b=0)),bits w 0,bits w (n/b),[],[]⟩) := by
  let f := frame w b a ts
  let w0 := bits w 0
  let ab := bits w a
  let q := bits w (n/b)
  let rem := bits (w+1) (n%b)
  let d := bits (w+1) b
  let x := bits w n
  have hq : n/b<2^w := (Nat.div_le_self ..).trans_lt hn
  have hz : 0<2^w := by positivity
  have e0 : step (.ready (frame w b a (()::ts)) x)=.wire f (SqrtSquareWireMachine.start x) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at hw
  have h1 := wire_lift f _ _ _ hw
  have e1 : step (.wire f ⟨.done,x,[],x.reverse⟩)=.divide ts w0 ab x (DivisionMachine.start x.reverse d) := rfl
  have hd := DivisionMachine.quotient_remainder_input_correct w b (by omega) hbw x
  simp only [x,bits_length,value_bits hn] at hd
  have h2 := divide_lift ts w0 ab x _ _ _ hd
  have e2 : step (.divide ts w0 ab x ⟨.done,[],d,q,rem,[],[],DivisionMachine.cleanInner⟩)=
    .clearOld f q rem x := rfl
  have e3 := clear_old f q rem x
  have e4 := clear_rem f q rem
  simp only [x,rem,bits_length] at e3 e4
  have hw' := PreservedCompareMachine.physical_conditional w 0 (n/b)
  simp only [conditional_spec hz hq,Nat.le_zero] at hw'
  have h5 := compare_lift ts d ab _ _ _ hw'
  have hr := join (join (join (join (one e0) h1) (one e1)) h2) (one e2)
  have hr' := join (join (join hr (show Within (w+1) _ _ from ⟨_,le_rfl,e3⟩))
    (show Within (w+1+1) _ _ from ⟨_,le_rfl,e4⟩)) h5
  simpa only [SqrtSquareWireMachine.price,DivisionMachine.sameWidth_price,PreservedCompareMachine.price,
    show 1+(5*w+2)+1+(22*w^2+42*w+8)+1+(w+1)+(w+1+1)+(8*w+3)=22*w^2+57*w+19 by omega] using hr'

theorem increment_to_ready {w b a n : ℕ} (ha : a+1<2^w) (ts : List Unit) :
    Within (28*w+17)
      (.compare ts (bits (w+1) b) (bits w a) ⟨.done false,bits w 0,bits w (n/b),[],[]⟩)
      (.ready (frame w b (a+1) ts) (bits w (n/b))) := by
  let d := bits (w+1) b
  let z := bits w 0
  let q := bits w (n/b)
  let f := frame w b (a+1) ts
  let r : CapArithmeticMachine.Result := ⟨bits w a,bits w 1,[],[],bits w (a+1)⟩
  have e0 : step (.compare ts d (bits w a) ⟨.done false,z,q,[],[]⟩)=
      .increment ts d z q (CapArithmeticMachine.start .add1 (bits w a)) := rfl
  obtain ⟨n,hn,e1⟩ := CapArithmeticMachine.physical_add1 ha
  obtain ⟨k,hk,e⟩ := increment_lift ts d z q n _ _ e1
  have e2 : step (.increment ts d z q (.done r))=
      .clearCount f q (bits w 1) (bits w a) := rfl
  have e3 := clear_count f q (bits w 1) (bits w a)
  have e4 := clear_one f q (bits w 1)
  simp only [bits_length] at e3 e4
  have h := join (join (join (join (one e0) (show Within (26*w+13) _ _ from ⟨k,hk.trans hn,e⟩))
    (one e2)) (show Within (w+1) _ _ from ⟨_,le_rfl,e3⟩)) (show Within (w+1) _ _ from ⟨_,le_rfl,e4⟩)
  simpa only [show 1+(26*w+13)+1+(w+1)+(w+1)=28*w+17 by omega] using h

def localPrice (w : ℕ) := 22*w^2+85*w+36

theorem log_source_step {w b s n : ℕ} (hw : 0<w) (hb : 2≤b) (hbw : b<2^w)
    (hs : s+1≤w) (hn : n<2^(s+1)) :
    (logRun w b (s+1) n).1=if n/b=0 then 0 else (logRun w b s (n/b)).1+1 := by
  have hfit := hn.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hq : n/b<2^w := (Nat.div_le_self ..).trans_lt hfit
  have hq' : n/b<2^s := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
    rw [pow_succ] at hn
    exact hn.trans_le (Nat.mul_le_mul_left _ hb)
  have ht := logRun_spec w b s (n/b) hw hb hbw (by omega) hq'
  have hlog : (logRun w b s (n/b)).1≤s := ht.1 ▸ ht.2.2
  have hInc : (logRun w b s (n/b)).1+1<2^w :=
    (Nat.succ_le_succ hlog).trans_lt (hs.trans_lt (Nat.lt_pow_self (by decide : 1<2)))
  simp only [logRun,pairAddress_spec hfit (by omega) hbw,conditional_spec (by positivity : 0<2^w) hq,Nat.le_zero]
  by_cases h : n/b=0
  · simp only [h,decide_true,ite_true]
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,plus_spec hInc]

theorem physical_log_prefix {w b s n a : ℕ} (hw : 0<w) (hb : 2≤b) (hbw : b<2^w)
    (hs : s≤w) (hn : n<2^s) (ha : a+s<2^w) :
    ∃ ts q, Within (s*localPrice w+1)
      (.ready (frame w b a (List.replicate s ())) (bits w n))
      (.done (frame w b (a+(logRun w b s n).1) ts) q) := by
  induction s generalizing n a with
  | zero =>
    exact ⟨[],bits w n,by simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,logRun,List.replicate_zero]
      using (show Within 1 (.ready (frame w b a []) (bits w n)) (.done (frame w b a []) (bits w n))
        from one rfl)⟩
  | succ s ih =>
    have hfit := hn.trans_le (Nat.pow_le_pow_right (by decide) hs)
    have hstep := quotient_and_test hb hbw hfit a (List.replicate s ())
    have e := log_source_step hw hb hbw hs hn
    by_cases hzero : n/b=0
    · have he : step (.compare (List.replicate s ()) (bits (w+1) b) (bits w a)
          ⟨.done true,bits w 0,bits w (n/b),[],[]⟩)=
        .done (frame w b a (List.replicate s ())) (bits w (n/b)) := rfl
      simp only [hzero,decide_true] at hstep
      have h' := join hstep (one (by simpa only [hzero] using he))
      obtain ⟨k,hk,he⟩ := h'
      refine ⟨List.replicate s (),bits w 0,k,?_,?_⟩
      · rw [Nat.succ_mul]; unfold localPrice; omega
      · simpa only [e,hzero,ite_true,Nat.add_zero,List.replicate_succ] using he
    · have hi : a+1<2^w := by omega
      have hq' : n/b<2^s := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
        rw [pow_succ] at hn
        exact hn.trans_le (Nat.mul_le_mul_left _ hb)
      have h := increment_to_ready (b := b) (n := n) hi (List.replicate s ())
      simp only [hzero,decide_false] at hstep
      obtain ⟨ts,q,hh⟩ := ih (by omega) hq' (show a+1+s<2^w by omega)
      have hf := join (join hstep h) hh
      refine ⟨ts,q,?_⟩
      simp only [e,hzero,ite_false,List.replicate_succ]
      rw [show (s+1)*localPrice w+1=22*w^2+57*w+19+(28*w+17)+(s*localPrice w+1)
        by rw [Nat.succ_mul]; unfold localPrice; omega]
      simpa only [show a+1+(logRun w b s (n/b)).1=a+((logRun w b s (n/b)).1+1) by omega] using hf

theorem physical_logRun {w b s n : ℕ} (hw : 0<w) (hb : 2≤b) (hbw : b<2^w)
    (hs : s≤w) (hn : n<2^s) :
    ∃ ts q, Within (s*localPrice w+1)
      (.ready (frame w b 0 (List.replicate s ())) (bits w n))
      (.done (frame w b (logRun w b s n).1 ts) q) := by
  have ht : 0+s<2^w := by simpa only [Nat.zero_add] using hs.trans_lt (Nat.lt_pow_self (by decide : 1<2))
  simpa only [Nat.zero_add] using physical_log_prefix hw hb hbw hs hn ht

end Patience.Orders.Query.RecipeLogMachine
