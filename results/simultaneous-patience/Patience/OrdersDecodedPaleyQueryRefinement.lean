module
public import Patience.OrdersDecodedPaleyQueryMachine

/-! # Drive exact degree-copy, decoder and field subroutine executions -/
@[expose] public section
namespace Patience.Orders.Query.DecodedPaleyQueryMachine

open Patience.Orders
open Patience.Orders.FieldSearch
open Patience.Orders.Binary

private theorem copy_stutter {A : Type} (c : StackFanoutMachine.Config A) (h : c.pc=.done)
    (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StackFanoutMachine.run,StackFanoutMachine.step,h,ih]

theorem prepare_degree (n : ℕ) (c : Config) (z : StackFanoutMachine.Config Unit)
    (hp : c.phase=.prepare) (h : StackFanoutMachine.run n c.degree=z) (ht : z.pc=.done) :
    ∃ k≤n+1, run k c={c with degree := z, phase := .left} := by
  induction n generalizing c with
  | zero =>
    change c.degree=z at h
    have hx : c.degree.pc=.done := by rw [h]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,hx,←h]
  | succ n ih =>
    by_cases q : c.degree.pc=.done
    · rw [copy_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with degree := StackFanoutMachine.step c.degree} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with degree := StackFanoutMachine.step c.degree} by simp [step,hp,q]]
      exact hj'

private theorem decoder_stutter (q : PaleyAddressDecodeMachine.Config)
    (h : decoderDone q.phase=true) (n : ℕ) : PaleyAddressDecodeMachine.run n q=q := by
  have hs : PaleyAddressDecodeMachine.step q=q := by
    cases e : q.phase <;> simp_all [decoderDone,PaleyAddressDecodeMachine.step]
  induction n with
  | zero => rfl
  | succ n ih => simp [PaleyAddressDecodeMachine.run,hs,ih]

def decoderClean (left : Bool) (c : Config) : Prop :=
  if left then c.left.count=[] else c.right.count=[]

theorem decoder_self (left : Bool) (c : Config) (h : decoderClean left c) :
    decoderWrite left c (decoderView left c)=c := by
  cases c with
  | mk p d l r f o =>
    cases d
    cases l
    cases r
    cases left <;> simp_all [decoderClean,decoderView,decoderWrite]

theorem decoder_write_clean (left : Bool) (c : Config) (q : PaleyAddressDecodeMachine.Config) :
    decoderClean left (decoderWrite left c q) := by cases left <;> simp [decoderClean,decoderWrite]

theorem decoder_write_write (left : Bool) (c : Config) (q z : PaleyAddressDecodeMachine.Config) :
    decoderWrite left (decoderWrite left c q) z=decoderWrite left c z := by cases left <;> rfl

theorem run_decoder (n : ℕ) (left : Bool) (c : Config) (z : PaleyAddressDecodeMachine.Config)
    (hp : c.phase=if left then .left else .right) (hb : decoderClean left c)
    (h : PaleyAddressDecodeMachine.run n (decoderView left c)=z) :
    ∃ k≤n, run k c=decoderWrite left c z := by
  induction n generalizing c with
  | zero =>
    change decoderView left c=z at h
    exact ⟨0,by omega,by rw [←h,decoder_self left c hb]; rfl⟩
  | succ n ih =>
    by_cases q : decoderDone (decoderView left c).phase=true
    · have e := decoder_stutter (decoderView left c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,decoder_self left c hb]; rfl⟩
    · let nc := decoderWrite left c (PaleyAddressDecodeMachine.step (decoderView left c))
      have es : step c=nc := by cases left <;> simp_all [step,decoderView,nc]
      have eh : PaleyAddressDecodeMachine.run n (decoderView left nc)=z := by
        rw [show decoderView left nc=PaleyAddressDecodeMachine.step (decoderView left c)
          from decoder_alias _ _ _]
        exact h
      have ep : nc.phase=(if left then .left else .right) := by cases left <;> exact hp
      obtain ⟨j,hj,hj'⟩ := ih nc ep (decoder_write_clean _ _ _) eh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,decoder_write_write]

theorem field_self (c : Config) (h₁ : c.field.mdl.degree=[])
    (h₂ : c.field.dif.left=[]) (h₃ : c.field.dif.right=[]) :
    fieldWrite c (fieldView c)=c := by
  cases c with
  | mk p d l r f o =>
    cases d
    cases l
    cases r
    cases f with | mk fp fl fr fm fe fd fs fo => cases fm; cases fd; simp_all [fieldWrite,fieldView]

theorem field_write_write (c : Config) (x y : FullFieldMachine.Config) :
    fieldWrite (fieldWrite c x) y=fieldWrite c y := rfl

private theorem field_stutter (q : FullFieldMachine.Config) (h : q.phase=.done) (n : ℕ) :
    FullFieldMachine.run n q=q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FullFieldMachine.run,FullFieldMachine.step,h,ih]

theorem run_field (n : ℕ) (c : Config) (z : FullFieldMachine.Config)
    (hp : c.phase=.field) (h₁ : c.field.mdl.degree=[])
    (h₂ : c.field.dif.left=[]) (h₃ : c.field.dif.right=[])
    (h : FullFieldMachine.run n (fieldView c)=z) :
    ∃ k≤n, run k c=fieldWrite c z := by
  induction n generalizing c with
  | zero =>
    change fieldView c=z at h
    exact ⟨0,by omega,by rw [←h,field_self c h₁ h₂ h₃]; rfl⟩
  | succ n ih =>
    by_cases q : c.field.phase=.done
    · have e := field_stutter (fieldView c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,field_self c h₁ h₂ h₃]; rfl⟩
    · let nc := fieldWrite c (FullFieldMachine.step (fieldView c))
      have es : step c=nc := by simp [step,hp,q,nc]
      have eh : FullFieldMachine.run n (fieldView nc)=z := by
        rw [show fieldView nc=FullFieldMachine.step (fieldView c) from field_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl rfl rfl eh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [es,hj']
      simp [nc,field_write_write]

/-- Full decoder output bank including infinity's empty trit bank. -/
theorem decode_frame {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a+1)) (hx : x.val<2^w) :
    ∃ n≤PaleyAddressDecodeMachine.decodePrice w a,
      let z := PaleyAddressDecodeMachine.run n
        (PaleyAddressDecodeMachine.start (bits w x.val) (List.replicate a ()))
      z.phase=.done (decodeWord a x).isSome ∧ z.count=[] ∧
        z.out=((decodeWord a x).map TernaryIterator.encode).getD [] := by
  revert hx
  refine Fin.cases ?_ (fun z => ?_) x
  · intro _
    refine ⟨5*w+a+4,by unfold PaleyAddressDecodeMachine.decodePrice; omega,?_⟩
    have e := PaleyAddressDecodeMachine.seed_infinity w (List.replicate a ())
    rw [List.length_replicate] at e
    let q := PaleyAddressDecodeMachine.run (5*w+a+4) (PaleyAddressDecodeMachine.start (bits w 0) (List.replicate a ()))
    change q.phase=.done false ∧ q.count=[] ∧ q.out=[]
    have hq : q=PaleyAddressDecodeMachine.infinityFrame := e
    rw [hq]
    exact ⟨rfl,rfl,rfl⟩
  · intro hz
    obtain ⟨n,hn,hp,_,hc,_,hr⟩ := PaleyAddressDecodeMachine.decodeWord_input hw z.succ hz
    refine ⟨n,hn,hp,hc,?_⟩
    let q := PaleyAddressDecodeMachine.run n
      (PaleyAddressDecodeMachine.start (bits w z.succ.val) (List.replicate a ()))
    have he : decodeWord a z.succ=some ((wordIndex a).symm z) := by
      simp [decodeWord,Equiv.trans_apply,finSuccEquiv_succ]
      rfl
    have hphase : q.phase=.done true := by simpa only [he,Option.isSome_some] using hp
    change q.out=((decodeWord a z.succ).map TernaryIterator.encode).getD []
    have hs : PaleyAddressDecodeMachine.result q=
        (decodeWord a z.succ).map TernaryIterator.encode := hr
    rw [PaleyAddressDecodeMachine.result,hphase,he,Option.map_some] at hs
    simpa [he] using hs

end Patience.Orders.Query.DecodedPaleyQueryMachine
