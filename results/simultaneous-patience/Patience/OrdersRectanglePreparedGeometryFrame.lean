module
public import Patience.OrdersRecipeNumberedGeometryMachine
public import Patience.OrdersRectanglePreparedTensorMachine

/-! # Exact original geometry owner through the raw preparation
Establish the concrete retained dimensions, coordinate and payoff-word owner
at cap normalization, then track it through the actual nested physical stages.
The endpoint is the existing prepared tensor execution, not a replacement or a
route that simply assumes the archived inputs. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedGeometryFrame

open Patience.Orders.Binary
abbrev Owner := RectangleRecipeInputMachine.Parked
abbrev Input := RectangleRecipeInputMachine.Config
abbrev Level := RectangleLevelMachine.Config
abbrev Depth := RectangleStockDepthMachine.Config
abbrev Stock := RectangleStockInitMachine.Config
abbrev Trace := RectangleGreedyTraceMachine.Config
abbrev Prepared := RectanglePreparedTensorMachine.Config

def inputOwner : Input → Option Owner
  | .normalize p _ => some p
  | _ => none

def levelOwner : Level → Option Owner
  | .levels p _ => some p.raw
  | .raw _ c => inputOwner c

def depthOwner : Depth → Option Owner
  | .choose p _ => some p.raw.raw
  | .raw c => levelOwner c

def stockOwner : Stock → Option Owner
  | .init p _ => some p.raw.raw.raw
  | .raw c => depthOwner c

def traceOwner : Trace → Option Owner
  | .trace p _ => some p.raw.raw.raw.raw
  | .raw c => stockOwner c

def preparedOwner : Prepared → Option Owner
  | .raw c => traceOwner c
  | .emit p _ | .literal p _ _ _ _ => some p.raw.raw.raw.raw.raw
  | .prepare s _ => some s.p.raw.raw.raw.raw.raw

theorem input_owner_step {c : Input} {p : Owner} (h : inputOwner c=some p) :
    inputOwner (RectangleRecipeInputMachine.step c)=some p := by
  cases c
  · simp [inputOwner] at h
  · exact h

theorem level_owner_step {c : Level} {p : Owner} (h : levelOwner c=some p) :
    levelOwner (RectangleLevelMachine.step c)=some p := by
  cases c with
  | levels _ _ => exact h
  | raw exp q =>
    have e : levelOwner (RectangleLevelMachine.step (.raw exp q))=
        inputOwner (RectangleRecipeInputMachine.step q) := by
      simp only [RectangleLevelMachine.step]
      split <;> rfl
    exact e.trans (input_owner_step h)

theorem depth_owner_step {c : Depth} {p : Owner} (h : depthOwner c=some p) :
    depthOwner (RectangleStockDepthMachine.step c)=some p := by
  simp only [RectangleStockDepthMachine.step]
  split
  all_goals simp_all [depthOwner,levelOwner]
  exact level_owner_step h

theorem stock_owner_step {c : Stock} {p : Owner} (h : stockOwner c=some p) :
    stockOwner (RectangleStockInitMachine.step c)=some p := by
  simp only [RectangleStockInitMachine.step]
  split
  all_goals simp_all [stockOwner,depthOwner]
  exact depth_owner_step h

theorem trace_owner_step {c : Trace} {p : Owner} (h : traceOwner c=some p) :
    traceOwner (RectangleGreedyTraceMachine.step c)=some p := by
  simp only [RectangleGreedyTraceMachine.step]
  split
  all_goals simp_all [traceOwner,stockOwner]
  exact stock_owner_step h

theorem prepared_owner_step {c : Prepared} {p : Owner} (h : preparedOwner c=some p) :
    preparedOwner (RectanglePreparedTensorMachine.step c)=some p := by
  simp only [RectanglePreparedTensorMachine.step]
  split
  all_goals simp_all [preparedOwner,traceOwner,RectanglePreparedTensorMachine.moved]
  exact trace_owner_step h

theorem prepared_owner_run {c : Prepared} {p : Owner} (h : preparedOwner c=some p) (n : ℕ) :
    preparedOwner (RectanglePreparedTensorMachine.run n c)=some p := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (prepared_owner_step h)

theorem prepare_done_run (s : RectanglePreparedTensorMachine.Saved)
    (c : TensorStreamGenerator.Config) (hc : c.phase=.done) (n : ℕ) :
    RectanglePreparedTensorMachine.run n (.prepare s c)=.prepare s c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have E : RectanglePreparedTensorMachine.step (.prepare s c)=.prepare s c := by
      rcases c with ⟨pc,src,mul,out⟩
      change pc=.done at hc
      subst pc
      rfl
    simpa only [RectanglePreparedTensorMachine.run,E] using ih

theorem original_normalized {w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    ∃ k, ∃ p : Owner, ∃ c,
      RectangleRecipeInputMachine.run k (RectangleRecipeInputMachine.start w m n rank q i j)=.normalize p c ∧
      p.dims=RectangleRawSimpleMachine.dim w m n rank ∧
      p.i=bits w i ∧ p.j=bits w j ∧ p.q=bits w q := by
  let T := min m n-rank+1
  let R := Query.cap T
  let ds := RectangleRawSimpleMachine.dim w m n rank
  let old := RectangleCapMachine.keep (RectangleRawSimpleMachine.spanData w (min m n) rank)
  obtain ⟨k,hk,z,b,r,hz,hr⟩ := RectangleCapMachine.large_cap_boundary (q:=q) hm hn hk hi hj hL
  obtain ⟨a,ha,e⟩ := RectangleRecipeInputMachine.cap_lift k _ _ hz
  let p : Owner := ⟨ds,bits w i,bits w j,bits w q,old,z,b,CapMachine.keep r⟩
  have H : RectangleRecipeInputMachine.Within (RectangleCapMachine.price w) _ _ := ⟨a,ha.trans hk,e⟩
  have E : RectangleRecipeInputMachine.step (.cap
      (.cap ds (bits w i) (bits w j) (bits w q) old (.done z b r)))=
    .normalize p (RecipeLengthMachine.start (bits (w+8) R)) := by
    change RectangleRecipeInputMachine.Config.normalize p (RecipeLengthMachine.start r.out)=_
    rw [hr]
  obtain ⟨v,_,hv⟩ := RectangleRecipeInputMachine.join H (RectangleRecipeInputMachine.one E)
  exact ⟨v,p,_,hv,rfl,rfl,rfl,rfl⟩

def atNormalized (exp : List Unit) (p : Owner) (c : RecipeLengthMachine.Config) : Prepared :=
  .raw (.raw (.raw (.raw (.raw exp (.normalize p c)))))

theorem original_checkpoint {w m n rank q i j : ℕ} (exp : List Unit)
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    ∃ k, ∃ p : Owner, ∃ c,
      RectanglePreparedTensorMachine.run k (RectanglePreparedTensorMachine.start exp w m n rank q i j)=
        atNormalized exp p c ∧ p.dims=RectangleRawSimpleMachine.dim w m n rank ∧
          p.i=bits w i ∧ p.j=bits w j ∧ p.q=bits w q := by
  obtain ⟨k,p,c,h,hm1,hm2,hm3,hm4⟩ := original_normalized (q:=q) hm hn hk hi hj hL
  obtain ⟨kl,_,hl⟩ := RectangleLevelMachine.raw_lift exp k _ _ h
  obtain ⟨kd,_,hd⟩ := RectangleStockDepthMachine.raw_lift kl _ _ hl
  obtain ⟨ks,_,hs⟩ := RectangleStockInitMachine.raw_lift kd _ _ hd
  obtain ⟨kt,_,ht⟩ := RectangleGreedyTraceMachine.raw_lift ks _ _ hs
  obtain ⟨kp,_,hp⟩ := RectanglePreparedTensorMachine.raw_lift kt _ _ ht
  exact ⟨kp,p,c,hp,hm1,hm2,hm3,hm4⟩

theorem terminal_matches {w m n rank q i j : ℕ} (exp : List Unit)
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (k : ℕ) (s : RectanglePreparedTensorMachine.Saved) (c : TensorStreamGenerator.Config) (hc : c.phase=.done)
    (h : RectanglePreparedTensorMachine.run k (RectanglePreparedTensorMachine.start exp w m n rank q i j)=.prepare s c) :
    let p := s.p.raw.raw.raw.raw.raw
    p.dims=RectangleRawSimpleMachine.dim w m n rank ∧ p.i=bits w i ∧ p.j=bits w j ∧ p.q=bits w q := by
  obtain ⟨a,p,z,ha,hD,hI,hJ,hQ⟩ := original_checkpoint (q:=q) exp hm hn hk hi hj hL
  have hle : a≤k := by
    by_contra hb
    have e : a=k+(a-k) := by omega
    have bad : atNormalized exp p z=.prepare s c := by
      rw [←ha,e,RectanglePreparedTensorMachine.run_add,h,prepare_done_run _ _ hc]
    cases bad
  have e : k=a+(k-a) := by omega
  have step : RectanglePreparedTensorMachine.run (k-a) (atNormalized exp p z)=.prepare s c := by
    rw [←ha,←RectanglePreparedTensorMachine.run_add,←e,h]
  have hown := prepared_owner_run (show preparedOwner (atNormalized exp p z)=some p from rfl) (k-a)
  rw [step] at hown
  have hp : s.p.raw.raw.raw.raw.raw=p := Option.some.inj hown
  rw [hp]
  exact ⟨hD,hI,hJ,hQ⟩

theorem physical_prepared_preserved {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    ∃ k≤RectanglePreparedTensorMachine.price A w R, ∃ s,
      RectanglePreparedTensorMachine.run k
        (RectanglePreparedTensorMachine.start (List.replicate (A+1) ()) w m n rank q i j)=
        .prepare s ⟨.done,[],⟨.done,[],[],bits (W+1) (width (recipe A R)),[],[],MultiplicationMachine.cleanInner⟩,
          TensorStreamMachine.prepared W (recipe A R)⟩ ∧
      s.template=List.replicate (W+1) false ∧ s.p.cap=bits W R ∧ s.p.order=bits W (width (recipe A R)) ∧
      let p := s.p.raw.raw.raw.raw.raw
      p.dims=RectangleRawSimpleMachine.dim w m n rank ∧ p.i=bits w i ∧ p.j=bits w j ∧ p.q=bits w q := by
  obtain ⟨k,hk',s,e,ht,hR,hr⟩ := RectanglePreparedTensorMachine.physical_raw_prepared (A:=A) (q:=q) hm hn hk hi hj hL
  exact ⟨k,hk',s,e,ht,hR,hr,terminal_matches _ hm hn hk hi hj hL k s _ rfl e⟩

end Patience.Orders.Query.RectanglePreparedGeometryFrame
