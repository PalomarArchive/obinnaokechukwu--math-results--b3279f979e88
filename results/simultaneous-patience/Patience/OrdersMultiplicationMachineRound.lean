module
public import Patience.OrdersMultiplicationMachineInner

/-! # Physical shift, mask, addition and result transfer for one bit -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

open ConditionalMachine (interleave)

theorem join {m n : ℕ} {c d e : Config} (hm : run m c=d) (hn : run n d=e) :
    run (m+n) c=e := by rw [run_add,hm,hn]

def roundPrice (w : ℕ) := 20*w+12

theorem round_correct (digit high : Bool) (rest acc xs ys : List Bool)
    (hshift : false::acc=xs++[high]) (h : xs.length=ys.length) :
    run (roundPrice xs.length) (digitState (digit::rest) ys acc) =
      digitState rest ys (Binary.subtract xs ((ys.map (digit && ·)).map (!·)) true).1 := by
  let n := xs.length
  let masked := ys.map (digit && ·)
  let words := interleave xs masked
  let picked := (Binary.subtract xs (masked.map (!·)) true).1
  have hm : xs.length=masked.length := by simpa only [masked,List.length_map] using h
  have hp : picked.length=n := subtract_length xs _ (by simpa only [List.length_map] using hm) true
  have hwords : words.length=2*n := ConditionalMachine.interleave_length xs masked hm
  have h0 : run 2 (digitState (digit::rest) ys acc) =
      ⟨.packFactor digit,rest,ys,xs++[high],[],[],cleanInner⟩ := by
    change (⟨.packFactor digit,rest,ys,false::acc,[],[],cleanInner⟩ : Config)=_
    rw [hshift]
  have h1 : run (5*n+2) ⟨.packFactor digit,rest,ys,xs++[high],[],[],cleanInner⟩ =
      ⟨.packetRead,rest,[],[],ys.reverse,words.reverse,cleanInner⟩ := by
    simpa only [List.append_nil] using packPhase xs ys h digit high rest [] [] cleanInner
  have h2 : run (4*n+1) ⟨.packetRead,rest,[],[],ys.reverse,words.reverse,cleanInner⟩ =
      ⟨.factorRead,rest,[],[],ys.reverse,[],{cleanInner with input := words}⟩ := by
    have hs := packetPhase words.reverse rest ys.reverse cleanInner
    simpa only [List.length_reverse,hwords,List.reverse_reverse,show cleanInner.input=[] from rfl,
      List.append_nil,show 2*(2*n)=4*n by omega] using hs
  have h3 : run (2*n+1)
      ⟨.factorRead,rest,[],[],ys.reverse,[],{cleanInner with input := words}⟩ =
      ⟨.launch,rest,ys,[],[],[],{cleanInner with input := words}⟩ := by
    simpa only [List.length_reverse,←h,List.reverse_reverse,List.append_nil] using
      factorPhase ys.reverse rest [] {cleanInner with input := words}
  have h4 : run 1 ⟨.launch,rest,ys,[],[],[],{cleanInner with input := words}⟩ =
      ⟨.inner,rest,ys,[],[],[],AdditionMachine.start words⟩ := rfl
  have h5 : run (5*n+3) ⟨.inner,rest,ys,[],[],[],AdditionMachine.start words⟩ =
      ⟨.payloadRead,rest,ys,[],[],[],{cleanInner with output := picked}⟩ :=
    innerPhase xs masked rest ys hm
  have h6 : run (2*n+1) ⟨.payloadRead,rest,ys,[],[],[],{cleanInner with output := picked}⟩ =
      ⟨.accumulatorRead,rest,ys,[],[],picked.reverse,cleanInner⟩ := by
    simpa only [hp,List.append_nil] using payloadPhase picked rest ys []
  have h7 : run (2*n+1) ⟨.accumulatorRead,rest,ys,[],[],picked.reverse,cleanInner⟩ =
      digitState rest ys picked := by
    simpa only [List.length_reverse,hp,List.reverse_reverse,List.append_nil] using
      accumulatorPhase picked.reverse rest ys []
  have finished := join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7
  change run (roundPrice n) _=_
  unfold roundPrice
  rw [show 20*n+12=2+(5*n+2)+(4*n+1)+(2*n+1)+1+(5*n+3)+(2*n+1)+(2*n+1) by omega]
  exact finished

end Patience.Orders.Binary.MultiplicationMachine
