module
public import Patience.OrdersRectangleRawLargePayoff
public import Patience.OrdersRectanglePreparedFallback

/-! # One physical raw rectangle branch driver with exact staged outcomes
The same original front driver reaches a fixed-width fallback answer or
the exact large-case handoff. The large continuation retains the established
actual staged geometry, address, factor, and score transitions. The statement
is not a fused executor nor a uniform machine-time polynomial majorant. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalComplete

open Patience.Orders.Binary
abbrev Raw := RectanglePreparedTensorMachine.Config
abbrev Word := List Bool
abbrev Handoff := RectanglePreparedGeometryHandoff.Config

inductive Config
  | active (c : Raw)
  | fallback (value : Word) (archive : Raw)
  | large (c : Handoff)

def select (c : Raw) : Option Config :=
  match RectanglePreparedFallback.takeRaw c with
  | some (v,p) => some (.fallback v p)
  | none =>
    match RectanglePreparedGeometryHandoff.step (.waiting c) with
    | z@(.loaded ..) => some (.large z)
    | .waiting _ => none

def step : Config → Config
  | .active c =>
    match select c with
    | some z => z
    | none => .active (RectanglePreparedTensorMachine.step c)
  | q => q

def start (A u m n rank q i j : ℕ) : Config :=
  .active (RectanglePreparedTensorMachine.start (List.replicate (A+1) ()) u m n rank q i j)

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

theorem selected_fallback_stable (c : Raw) (h : (RectanglePreparedFallback.takeRaw c).isSome=true) :
    RectanglePreparedTensorMachine.step c=c := by
  unfold RectanglePreparedFallback.takeRaw at h
  split at h
  · rename_i exp z
    cases e : RectanglePreparedFallback.takeSimple z with
    | none => simp [e] at h
    | some a =>
      obtain ⟨v,q⟩ := a
      exact RectanglePreparedFallback.fallback_still exp z v q e
  · simp at h

theorem selected_stable (c : Raw) (h : (select c).isSome=true) :
    RectanglePreparedTensorMachine.step c=c := by
  cases e : RectanglePreparedFallback.takeRaw c with
  | some p => exact selected_fallback_stable c (by simp [e])
  | none =>
    cases c with
    | raw c => simp [select,e,RectanglePreparedGeometryHandoff.step] at h
    | emit p c => simp [select,e,RectanglePreparedGeometryHandoff.step] at h
    | literal p a b c d => simp [select,e,RectanglePreparedGeometryHandoff.step] at h
    | prepare p c =>
      by_cases hc : c.phase=.done
      · exact RectanglePreparedGeometryFrame.prepare_done_run p c hc 1
      · simp [select,e,RectanglePreparedGeometryHandoff.step,hc] at h

theorem raw_lift {n : ℕ} {a z : Raw}
    (h : RectanglePreparedTensorMachine.run n a=z) : Within n (.active a) (.active z) := by
  exact lift .active RectanglePreparedTensorMachine.run RectanglePreparedTensorMachine.step
    (fun c => (select c).isSome=true) (fun _ => rfl) (fun _ _ => rfl) selected_stable
    (by intro c hc; cases e : select c with
        | none => simp [step,e]
        | some a => simp [e] at hc) n a z h

theorem dispatched {n : ℕ} {a z : Raw} {c : Config}
    (h : RectanglePreparedTensorMachine.run n a=z) (s : select z=some c) : Within (n+1) (.active a) c := by
  exact join (raw_lift h) (one (by simp [step,s]))

theorem physical_fallback {A u m n rank q i j : ℕ}
    (hm : m<2^u) (hn : n<2^u) (hk : rank<2^u) (hi : i<2^u) (hj : j<2^u)
    (hr : ¬i<min m n ∨ ¬j<min m n ∨ ¬23≤min m n-rank+1) :
    ∃ a, Within (RectanglePreparedFallback.price u+1) (start A u m n rank q i j)
      (.fallback (bits u (rectPayoff A m n rank q i j)) a) := by
  obtain ⟨k,hk',s,a,h,e⟩ := RectanglePreparedFallback.physical_shared_fallback
    (A:=A) (q:=q) (List.replicate (A+1) ()) hm hn hk hi hj hr
  exact ⟨a,widen (Nat.add_le_add_right hk' _) (dispatched h (by simp [select,e]))⟩

def price (A u m n rank : ℕ) : ℕ :=
  let R := cap (min m n-rank+1)
  let w := W (lastLevel A R+1) R
  max (RectanglePreparedFallback.price u+1) (RectangleRawLargePayoff.price A u w R)

def largeInput (A u m n rank q i j : ℕ) (p : RectangleRawLargePayoff.Prior) : Handoff :=
  let R := cap (min m n-rank+1)
  let w := W (lastLevel A R+1) R
  let fs := recipe A R
  .loaded p (TensorStreamMachine.prepared w fs) (List.replicate w false)
    (RecipeRawGeometryOperandsMachine.start (bits u m) (bits u n) (bits w (width fs))
      (bits u q) (bits u i) (bits u j))

inductive Ran (A u m n rank q i j : ℕ) (out : Word) : ℕ → Prop
  | fallback (p : Raw)
      (h : Within (RectanglePreparedFallback.price u+1) (start A u m n rank q i j) (.fallback out p)) :
      Ran A u m n rank q i j out (RectanglePreparedFallback.price u+1)
  | large (clock b : ℕ) (p : RectangleRawLargePayoff.Prior) (hb : b≤clock)
      (branch : Within b (start A u m n rank q i j) (.large (largeInput A u m n rank q i j p)))
      (ran : RectangleRawLargePayoff.Ran A u m n rank q i j out clock) :
      Ran A u m n rank q i j out clock

theorem physical_raw_rectangle {A u m n rank q i j : ℕ}
    (hm : m<2^u) (hn : n<2^u) (hk : rank<2^u) (hkp : 0<rank) (hq : q<2^u)
    (hi : i<2^u) (hj : j<2^u) :
    ∃ ticks≤price A u m n rank, Ran A u m n rank q i j (bits u (rectPayoff A m n rank q i j)) ticks := by
  by_cases h : i<min m n ∧ j<min m n ∧ 23≤min m n-rank+1
  · obtain ⟨k,hk',r⟩ := RectangleRawLargePayoff.physical_inside_large (A:=A) (q:=q)
      hm hn hk hkp hq h.1 h.2.1 h.2.2
    have hr := r.chain
    obtain ⟨s,c,p,sh,x,y,i',j',t0,t1,t2,t3,hI,hJ,bt,e,he,
      h1,e1,eq1,h2,e2,eq2,h3,b,hk0⟩ := hr
    have H := dispatched e (show select (.prepare s c)=some (.large (largeInput A u m n rank q i j p)) by
      simp only [select,RectanglePreparedFallback.takeRaw,he,largeInput])
    have hprefix : t0+1≤k := by omega
    exact ⟨k,hk'.trans (le_max_right ..),Ran.large k (t0+1) p hprefix H r⟩
  · have hf : ¬i<min m n ∨ ¬j<min m n ∨ ¬23≤min m n-rank+1 := by
      by_cases a : i<min m n
      · by_cases b : j<min m n
        · exact .inr (.inr (fun k => h ⟨a,b,k⟩))
        · exact .inr (.inl b)
      · exact .inl a
    obtain ⟨p,hp⟩ := physical_fallback (A:=A) (q:=q) hm hn hk hi hj hf
    exact ⟨_,le_max_left ..,Ran.fallback p hp⟩

end Patience.Orders.Query.RectanglePhysicalComplete
