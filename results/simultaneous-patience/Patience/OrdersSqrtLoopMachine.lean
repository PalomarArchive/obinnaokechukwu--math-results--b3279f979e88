module
public import Patience.OrdersSqrtRearmMachine

/-! # The existing sqrtScan loop on a padded physical input frame
One unary token is consumed per source bit. The trial sees the actual
root and onehot banks, then checked rearming retires the old square and
unselected root before another source bit. There is no hidden array of
onehot words or implicit intermediate storage reset. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtLoopMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Trial := SqrtTrialMachine.Config
abbrev Rearm := SqrtRearmMachine.Config

inductive Config
  | ready (todo : List Unit) (a root onehot : Word)
  | trial (todo : List Unit) (c : Trial)
  | rearm (todo : List Unit) (c : Rearm)
  | done (a root onehot : Word)
deriving DecidableEq, Repr

abbrev Control := Bool ⊕ (SqrtTrialMachine.Control ⊕ SqrtRearmMachine.Phase)

def control : Config → Control
  | .ready .. => .inl false
  | .trial _ c => .inr (.inl (SqrtTrialMachine.control c))
  | .rearm _ c => .inr (.inr c.pc)
  | .done .. => .inl true

def step : Config → Config
  | .ready todo a root onehot =>
    match todo with
    | [] => .done a root onehot
    | _::tail => .trial tail (SqrtTrialMachine.start a root onehot)
  | .trial todo c =>
    match c with
    | .done f b s ok => .rearm todo (SqrtRearmMachine.start f.radicand f.oldRoot f.onehot b s ok)
    | _ => .trial todo (SqrtTrialMachine.step c)
  | .rearm todo c =>
    match c with
    | ⟨.done,a,r,[],[],[],[],hot⟩ => .ready todo a r hot
    | _ => .rearm todo (SqrtRearmMachine.step c)
  | .done a r h => .done a r h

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

def trialDone (c : Trial) : Prop := ∃ f b s ok, c=.done f b s ok

theorem trial_stable (c : Trial) (h : trialDone c) (n : ℕ) :
    SqrtTrialMachine.run n c=c := by
  obtain ⟨f,b,s,ok,e⟩ := h
  subst c
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem trial_lift (ts : List Unit) (n : ℕ) (q z : Trial)
    (e : SqrtTrialMachine.run n q=z) : Within n (.trial ts q) (.trial ts z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : trialDone q
    · rw [trial_stable _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (SqrtTrialMachine.step q) e
      have hs : step (.trial ts q)=.trial ts (SqrtTrialMachine.step q) := by
        cases q <;> first | rfl | exact False.elim (h ⟨_,_,_,_,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,hs] using he⟩

theorem rearm_stable (c : Rearm) (h : c.pc=.done) (n : ℕ) :
    SqrtRearmMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtRearmMachine.run,SqrtRearmMachine.step,h] using ih

theorem rearm_lift (ts : List Unit) (n : ℕ) (q z : Rearm)
    (e : SqrtRearmMachine.run n q=z) : Within n (.rearm ts q) (.rearm ts z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases h : q.pc=.done
    · rw [rearm_stable _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (SqrtRearmMachine.step q) e
      have hs : step (.rearm ts q)=.rearm ts (SqrtRearmMachine.step q) := by
        rcases q with ⟨pc,a,r,junk,sq,hot,scratch,out⟩
        cases pc <;> first | rfl | exact False.elim (h rfl)
      exact ⟨k+1,by omega,by simpa only [run,hs] using he⟩

def hot : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n

theorem hot_shift (n : ℕ) : hot (n+1)/2=hot n := by
  cases n with
  | zero => rfl
  | succ n => simp only [hot,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]

def localPrice (w : ℕ) := 20*w^2+55*w+25

theorem physical_iter {w a r n : ℕ} (hw : 0<w) (hb : r+2^n<2^w) (hs : (r+2^n)^2<2^w)
    (ts : List Unit) :
    Within (localPrice w) (.ready (()::ts) (bits w a) (bits w r) (bits w (hot (n+1))))
      (.ready ts (bits w a) (bits w (SqrtTrialMachine.nextRoot w a r n)) (bits w (hot n))) := by
  let b := r+2^n
  let ok := (conditional w a (b*b)).1.2
  have hs' : b*b<2^w := by simpa only [b,pow_two] using hs
  have prep : step (.ready (()::ts) (bits w a) (bits w r) (bits w (hot (n+1))))=
      .trial ts (SqrtTrialMachine.start (bits w a) (bits w r) (bits w (2^n))) := rfl
  obtain ⟨k,hk,h⟩ := SqrtTrialMachine.physical_trial (a := a) hb hs'
  obtain ⟨k',hk',e⟩ := trial_lift ts k _ _ h
  let re := SqrtRearmMachine.start (bits w a) (bits w r) (bits w (2^n)) (bits w b) (bits w (b*b)) ok
  have et : step (.trial ts (.done ⟨bits w a,bits w r,bits w (2^n)⟩ (bits w b) (bits w (b*b)) ok))=
      .rearm ts re := rfl
  have hh : hot (n+1)<2^w := by simp only [hot]; omega
  have en : (if ok then b else r)=SqrtTrialMachine.nextRoot w a r n := by
    simp only [SqrtTrialMachine.nextRoot,plus_spec hb,mulW_spec hb hb hs',ok,b]
  have rr : SqrtRearmMachine.run (6*w+2) re =
      ⟨.done,bits w a,bits w (SqrtTrialMachine.nextRoot w a r n),[],[],[],[],bits w (hot n)⟩ := by
    obtain ⟨v,hv⟩ : ∃ v, w=v+1 := ⟨w-1,by omega⟩
    have h := SqrtRearmMachine.input v a r (hot (n+1)) b (b*b) (by simpa only [hv] using hh) ok
    rw [←hv,en,hot_shift] at h
    exact h
  obtain ⟨j,hj,eh⟩ := rearm_lift ts _ _ _ rr
  have er : step (.rearm ts
      ⟨.done,bits w a,bits w (SqrtTrialMachine.nextRoot w a r n),[],[],[],[],bits w (hot n)⟩)=
    .ready ts (bits w a) (bits w (SqrtTrialMachine.nextRoot w a r n)) (bits w (hot n)) := rfl
  have htrial : Within (20*w^2+49*w+20) (.trial ts
      (SqrtTrialMachine.start (bits w a) (bits w r) (bits w (2^n))))
      (.trial ts (.done ⟨bits w a,bits w r,bits w (2^n)⟩ (bits w b) (bits w (b*b)) ok)) :=
    ⟨k',hk'.trans hk,e⟩
  have hretire : Within (6*w+2) (.rearm ts re) (.rearm ts
      ⟨.done,bits w a,bits w (SqrtTrialMachine.nextRoot w a r n),[],[],[],[],bits w (hot n)⟩) :=
    ⟨j,hj,eh⟩
  rw [show localPrice w=1+(20*w^2+49*w+20)+1+(6*w+2)+1 by unfold localPrice; omega]
  exact join (join (join (join (one prep) htrial) (one et)) hretire) (one er)

theorem trial_preserves_source_range {w a r n : ℕ} (ha : a<2^w)
    (hf : r+2^(n+1)≤2^(w/2)) (hl : r≤a.sqrt) (hu : a.sqrt<r+2^(n+1)) :
    let b := r+2^n
    let r' := SqrtTrialMachine.nextRoot w a r n
    b<2^w ∧ b^2<2^w ∧ r'+2^n≤2^(w/2) ∧ r'≤a.sqrt ∧ a.sqrt<r'+2^n := by
  let b := r+2^n
  have hp : 0<2^n := by positivity
  have hfull : b+2^n≤2^(w/2) := by simpa only [b,pow_succ,Nat.mul_two,Nat.add_assoc] using hf
  have hu' : a.sqrt<b+2^n := by simpa only [b,pow_succ,Nat.mul_two,Nat.add_assoc] using hu
  have hfit : b<2^(w/2) := by omega
  have hbw : b<2^w := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsq : b*b<2^w := by
    have hh := (Nat.mul_le_mul_left b hfit.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hfit (by positivity : 0<2^(w/2)))
    rw [←pow_add] at hh
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have e : SqrtTrialMachine.nextRoot w a r n=(if b*b≤a then b else r) := by
    simp [SqrtTrialMachine.nextRoot,plus_spec hbw,mulW_spec hbw hbw hsq,conditional_spec ha hsq,b]
  change b<2^w ∧ b^2<2^w ∧ _ ∧ _ ∧ _
  rw [e]
  refine ⟨hbw,by simpa only [pow_two] using hsq,?_⟩
  by_cases hs : b*b≤a
  · simp only [hs,ite_true]
    exact ⟨hfull,Nat.le_sqrt.2 hs,hu'⟩
  · simp only [hs,ite_false]
    exact ⟨hfit.le,hl,Nat.sqrt_lt.2 (Nat.lt_of_not_ge hs)⟩

theorem physical_scan {w a n r : ℕ} (hw : 0<w) (ha : a<2^w)
    (hf : r+2^n≤2^(w/2)) (hl : r≤a.sqrt) (hu : a.sqrt<r+2^n) :
    Within (n*localPrice w+1)
      (.ready (List.replicate n ()) (bits w a) (bits w r) (bits w (hot n)))
      (.done (bits w a) (bits w (sqrtScan w a n r).1) (bits w 0)) := by
  induction n generalizing r with
  | zero =>
    simpa only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,hot,sqrtScan] using
      (show Within 1 (.ready [] (bits w a) (bits w r) (bits w 0))
        (.done (bits w a) (bits w r) (bits w 0)) from one rfl)
  | succ n ih =>
    obtain ⟨hb,hs,hf',hl',hu'⟩ := trial_preserves_source_range ha hf hl hu
    have e := physical_iter (a := a) hw hb hs (List.replicate n ())
    have h := ih hf' hl' hu'
    have h' := join e h
    rw [SqrtTrialMachine.exact_source_sqrtSucc]
    rw [show (n+1)*localPrice w+1=localPrice w+(n*localPrice w+1) by rw [Nat.succ_mul]; omega]
    simpa only [List.replicate_succ] using h'

def start (ell a : ℕ) : Config :=
  .ready (List.replicate ell ()) (bits (sqrtWidth ell) a) (bits (sqrtWidth ell) 0)
    (bits (sqrtWidth ell) (hot ell))

theorem physical_sqrtRun {ell a : ℕ} (ha : a<2^ell) :
    Within (ell*localPrice (sqrtWidth ell)+1) (start ell a)
      (.done (bits (sqrtWidth ell) a) (bits (sqrtWidth ell) (sqrtRun ell a).1)
        (bits (sqrtWidth ell) 0)) := by
  let w := sqrtWidth ell
  have hw : 0<w := by unfold w sqrtWidth; omega
  have hwidth : w/2=ell := by unfold w sqrtWidth; omega
  have ha' : a<2^w := ha.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w sqrtWidth; omega))
  have hf : 0+2^ell≤2^(w/2) := by simp [hwidth]
  have hu : a.sqrt<0+2^ell := by simpa only [Nat.zero_add] using (Nat.sqrt_le_self a).trans_lt ha
  exact physical_scan hw ha' hf (Nat.zero_le _) hu

end Patience.Orders.Query.SqrtLoopMachine
