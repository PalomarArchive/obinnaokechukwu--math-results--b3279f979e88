module
public import Patience.OrdersSqrtInitMachine
public import Patience.OrdersSqrtLoopMachine

/-! # Actual full raw-word sqrtRun
The physical input initializer emits precisely the root loop's
radicand, count, zero root and onehot banks. One finite handoff
consumes that same frame, and the existing source loop computes
integer square root. -/
@[expose] public section
namespace Patience.Orders.Query.RawSqrtMachine

open Patience.Orders.Binary

abbrev Init := SqrtInitMachine.Config
abbrev Loop := SqrtLoopMachine.Config

inductive Config
  | init (c : Init)
  | loop (c : Loop)
deriving DecidableEq, Repr

abbrev Control := SqrtInitMachine.Phase ⊕ SqrtLoopMachine.Control

def control : Config → Control
  | .init c => .inl c.pc
  | .loop c => .inr (SqrtLoopMachine.control c)

def step : Config → Config
  | .init c =>
    match c with
    | ⟨.done,[],[],[],a,h,r,todo⟩ => .loop (.ready todo a r h)
    | _ => .init (SqrtInitMachine.step c)
  | .loop c => .loop (SqrtLoopMachine.step c)

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c d : Config) : Prop := ∃ k≤n, run k c=d

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem init_stable (c : Init) (h : c.pc=.done) (n : ℕ) :
    SqrtInitMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtInitMachine.run,SqrtInitMachine.step,h] using ih

theorem init_lift (n : ℕ) (q z : Init) (e : SqrtInitMachine.run n q=z) :
    Within n (.init q) (.init z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases h : q.pc=.done
    · rw [init_stable _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (SqrtInitMachine.step q) e
      have hs : step (.init q)=.init (SqrtInitMachine.step q) := by
        rcases q with ⟨pc,raw,revA,revHot,arg,hot,root,todo⟩
        cases pc <;> first | rfl | exact False.elim (h rfl)
      exact ⟨k+1,by omega,by simpa only [run,hs] using he⟩

theorem loop_run (n : ℕ) (c : Loop) : run n (.loop c)=.loop (SqrtLoopMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

theorem marker_bits (xs : List Bool) :
    SqrtInitMachine.marker xs=bits xs.length (SqrtLoopMachine.hot xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hz : 2^(ys.length+1)%2=0 := by rw [pow_succ]; omega
      have hd : 2^(ys.length+1)/2=2^ys.length := by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
      change false::SqrtInitMachine.marker (y::ys)=bits (ys.length+1+1) (2^(ys.length+1))
      rw [bits,hz,hd,ih]
      rfl

theorem hot_fits (ell : ℕ) : SqrtLoopMachine.hot ell<2^ell := by
  cases ell with
  | zero => decide
  | succ n =>
    simp only [SqrtLoopMachine.hot,pow_succ]
    have h : 0<2^n := by positivity
    omega

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem raw_init {ell a : ℕ} (ha : a<2^ell) :
    SqrtInitMachine.run (12*ell+6) (SqrtInitMachine.start (bits ell a))=
      ⟨.done,[],[],[],bits (sqrtWidth ell) a,bits (sqrtWidth ell) (SqrtLoopMachine.hot ell),
        bits (sqrtWidth ell) 0,List.replicate ell ()⟩ := by
  have h := SqrtInitMachine.input (bits ell a)
  simp only [marker_bits,bits_length] at h
  have hw : ell+(ell+1)=sqrtWidth ell := by unfold sqrtWidth; omega
  rw [SpanPacketMachine.high_zeros ha (ell+1),SpanPacketMachine.high_zeros (hot_fits ell) (ell+1),
    ←bits_zero,hw] at h
  exact h

def price (ell : ℕ) := ell*SqrtLoopMachine.localPrice (sqrtWidth ell)+12*ell+8

theorem physical_raw_sqrt {ell a : ℕ} (ha : a<2^ell) :
    Within (price ell) (.init (SqrtInitMachine.start (bits ell a)))
      (.loop (.done (bits (sqrtWidth ell) a) (bits (sqrtWidth ell) (sqrtRun ell a).1)
        (bits (sqrtWidth ell) 0))) := by
  have h := init_lift _ _ _ (raw_init ha)
  have he : step (.init ⟨.done,[],[],[],bits (sqrtWidth ell) a,
      bits (sqrtWidth ell) (SqrtLoopMachine.hot ell),bits (sqrtWidth ell) 0,List.replicate ell ()⟩)=
      .loop (SqrtLoopMachine.start ell a) := rfl
  obtain ⟨k,hk,e⟩ := SqrtLoopMachine.physical_sqrtRun ha
  have hl : Within (ell*SqrtLoopMachine.localPrice (sqrtWidth ell)+1)
      (.loop (SqrtLoopMachine.start ell a))
      (.loop (.done (bits (sqrtWidth ell) a) (bits (sqrtWidth ell) (sqrtRun ell a).1)
        (bits (sqrtWidth ell) 0))) := ⟨k,hk,by rw [loop_run,e]⟩
  rw [show price ell=12*ell+6+1+(ell*SqrtLoopMachine.localPrice (sqrtWidth ell)+1) by unfold price; omega]
  exact join (join h (one he)) hl

theorem exact_integer_sqrt {ell a : ℕ} (ha : a<2^ell) :
    Within (price ell) (.init (SqrtInitMachine.start (bits ell a)))
      (.loop (.done (bits (sqrtWidth ell) a) (bits (sqrtWidth ell) a.sqrt)
        (bits (sqrtWidth ell) 0))) := by
  have h := physical_raw_sqrt ha
  rwa [sqrtRun_spec ha] at h

end Patience.Orders.Query.RawSqrtMachine
