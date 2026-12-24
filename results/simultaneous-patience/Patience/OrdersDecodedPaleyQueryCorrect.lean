module
public import Patience.OrdersDecodedPaleyQueryRefinement

/-! # Literal Paley query on two fitting physical binary addresses -/
@[expose] public section
namespace Patience.Orders.Query.DecodedPaleyQueryMachine

open Patience.Orders
open Patience.Orders.FieldSearch
open Patience.Orders.Binary

def queryPrice (w a : ℕ) : ℕ :=
  6*a+8+2*PaleyAddressDecodeMachine.decodePrice w a+FullFieldMachine.fieldPrice a

def launchState (c : Config) : Config :=
  { c with
    phase := .field
    field := {c.field with
      presentLeft := decoderPresent c.left.phase
      presentRight := decoderPresent c.right.phase} }

theorem launch_field (c : Config) (n : List Unit) (xs ys : Option (List K))
    (hf : c.field=FullFieldMachine.start [] none none)
    (hd : c.degree.source=n)
    (hl : c.left.phase=.done xs.isSome) (hr : c.right.phase=.done ys.isSome)
    (hx : c.left.out=xs.getD []) (hy : c.right.out=ys.getD []) :
    fieldView (launchState c)=FullFieldMachine.start n xs ys := by
  unfold fieldView launchState
  rw [hf,hd,hl,hr,hx,hy]
  cases xs <;> cases ys <;> rfl

def answered (c : Config) (b : Bool) (xs ys : List K) : Prop :=
  c.phase=.done ∧ c.out=[b] ∧ c.left.out=xs ∧ c.right.out=ys

/-- Exact existing Paley bit from fixed-width binary i and k and one
unary degree input. Both addresses are already in the source Fin type.
They are consumed by checked physical decoders, whose canonical
results remain in their banks after the checked field sign query. -/
theorem paley_input {w : ℕ} (hw : 3<2^w) (j : ℕ)
    (i k : Fin (3^(2*j+1)+1)) (hi : i.val<2^w) (hk : k.val<2^w) :
    ∃ n≤queryPrice w (2*j+1),
      let a := 2*j+1
      let z := run n (start (List.replicate a ()) (bits w i.val) (bits w k.val))
      answered z (paleyBit j i k)
        (((decodeWord a i).map TernaryIterator.encode).getD [])
        (((decodeWord a k).map TernaryIterator.encode).getD []) := by
  let a := 2*j+1
  let I := List.replicate a ()
  let xb := bits w i.val
  let yb := bits w k.val
  let xs := (decodeWord a i).map TernaryIterator.encode
  let ys := (decodeWord a k).map TernaryIterator.encode
  let c := start I xb yb
  let ic : StackFanoutMachine.Config Unit := ⟨.done,true,I,[],I,I⟩
  let c1 := {c with degree := ic, phase := .left}
  obtain ⟨m,hm,em⟩ := prepare_degree (6*I.length+2) c ic rfl (StackFanoutMachine.fanout_double I) rfl
  obtain ⟨n,hn,hl,hlc,hlo⟩ := decode_frame hw i hi
  let l := PaleyAddressDecodeMachine.run n (PaleyAddressDecodeMachine.start xb I)
  obtain ⟨p,hp,ep⟩ := run_decoder n true c1 l rfl rfl rfl
  let c2 := decoderWrite true c1 l
  let c3 := {c2 with phase := .right}
  have hlphase : c2.left.phase=.done xs.isSome := by
    change l.phase=.done xs.isSome
    simpa only [xs,Option.isSome_map] using hl
  have e3 : run 1 c2=c3 := by simp [run,step,show c2.phase=.left from rfl,hlphase,decoderDone,c3]
  obtain ⟨r,hr,ht,htc,hto⟩ := decode_frame hw k hk
  let q := PaleyAddressDecodeMachine.run r (PaleyAddressDecodeMachine.start yb I)
  obtain ⟨s,hs,es⟩ := run_decoder r false c3 q rfl rfl rfl
  let c4 := decoderWrite false c3 q
  let c5 := {c4 with phase := .launch}
  have htphase : c4.right.phase=.done ys.isSome := by
    change q.phase=.done ys.isSome
    simpa only [ys,Option.isSome_map] using ht
  have e5 : run 1 c4=c5 := by simp [run,step,show c4.phase=.right from rfl,htphase,decoderDone,c5]
  let c6 := launchState c5
  have e6 : run 1 c5=c6 := rfl
  have hF : fieldView c6=FullFieldMachine.start I xs ys :=
    launch_field c5 I xs ys rfl rfl hlphase htphase hlo hto
  obtain ⟨t,htim,hfield⟩ := FullFieldMachine.paleyBit_input j i k
  let f := FullFieldMachine.run t (fieldView c6)
  have ha : FullFieldMachine.answered f (paleyBit j i k) (xs.getD []) (ys.getD []) := by
    simpa only [f,hF] using hfield
  obtain ⟨g,hg,eg⟩ := run_field t c6 f rfl rfl rfl rfl rfl
  let c7 := fieldWrite c6 f
  have final : answered (run 2 c7) (paleyBit j i k) (xs.getD []) (ys.getD []) := by
    have hp' : c7.phase=.field := rfl
    have hd : c7.field.phase=.done := ha.1
    have hb : c7.field.out=[paleyBit j i k] := ha.2.1
    have hx : c7.left.out=xs.getD [] := ha.2.2.1
    have hy : c7.right.out=ys.getD [] := ha.2.2.2
    have e8 : run 1 c7={c7 with phase := .emit (paleyBit j i k)} := by
      simp only [run,step,hp',hd,ite_true,hb]
    rw [run_add 1 1,e8]
    have ho : c7.out=[] := rfl
    simp only [answered,run,step,ho,hx,hy, true_and]
  refine ⟨m+p+1+s+1+1+g+2,?_ ,?_⟩
  · have hI : I.length=a := List.length_replicate
    change m+p+1+s+1+1+g+2≤queryPrice w a
    unfold queryPrice
    change n≤PaleyAddressDecodeMachine.decodePrice w a at hn
    change r≤PaleyAddressDecodeMachine.decodePrice w a at hr
    change t≤FullFieldMachine.fieldPrice a at htim
    omega
  · change answered (run (m+p+1+s+1+1+g+2) c) (paleyBit j i k) (xs.getD []) (ys.getD [])
    rw [run_add (m+p+1+s+1+1+g) 2,run_add (m+p+1+s+1+1) g,
      run_add (m+p+1+s+1) 1,run_add (m+p+1+s) 1,run_add (m+p+1) s,
      run_add (m+p) 1,run_add m p,em]
    change answered (run 2 (run g (run 1 (run 1 (run s (run 1 (run p c1))))))) _ _ _
    rw [ep]
    change answered (run 2 (run g (run 1 (run 1 (run s (run 1 c2)))))) _ _ _
    rw [e3,es]
    change answered (run 2 (run g (run 1 (run 1 c4)))) _ _ _
    rw [e5,e6,eg]
    exact final

/-- The same physical sign bit is literally the first projection of
the binary-addressed fullPaley query, not its numeric gate subtotal. -/
theorem fullPaley_input {w : ℕ} (hw : 3<2^w) (j : ℕ)
    (i k : Fin (3^(2*j+1)+1)) (hi : i.val<2^w) (hk : k.val<2^w) (hQ : 3^(2*j+1)≤2^w) :
    ∃ n≤queryPrice w (2*j+1),
      let a := 2*j+1
      let z := run n (start (List.replicate a ()) (bits w i.val) (bits w k.val))
      z.phase=.done ∧ z.out=[(fullPaley w j i k).1] := by
  obtain ⟨n,hn,h⟩ := paley_input hw j i k hi hk
  exact ⟨n,hn,h.1,by simpa only [(fullPaley_spec w j hw hQ i k).1] using h.2.1⟩

end Patience.Orders.Query.DecodedPaleyQueryMachine
