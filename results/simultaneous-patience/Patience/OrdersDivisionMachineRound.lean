module
public import Patience.OrdersDivisionMachineInner

/-! # Exact physical transition count of one long-division column -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

open ConditionalMachine (interleave)

theorem join {m n : ℕ} {c d e : Config} (hm : run m c=d) (hn : run n d=e) :
    run (m+n) c=e := by rw [run_add,hm,hn]

def roundPrice (ell : ℕ) := 22*ell+15

theorem round_correct (b high : Bool) (rest q low ds : List Bool)
    (h : (b::low).length=ds.length) :
    run (roundPrice (b::low).length) (digitState (b::rest) ds q (low++[high])) =
      let z := Binary.subtract (b::low) ds false
      digitState rest ds ((!z.2)::q) (if z.2 then b::low else z.1) := by
  let xs := b::low
  let n := xs.length
  let words := interleave xs ds
  let z := Binary.subtract xs ds false
  let picked := if z.2 then xs else z.1
  have hx : n=ds.length := h
  have hp : picked.length=n := by
    unfold picked
    split
    · rfl
    · exact subtract_length xs ds h false
  have hwords : words.length=2*n := ConditionalMachine.interleave_length xs ds h
  have h0 : run 2 (digitState (b::rest) ds q (low++[high])) =
      ⟨.packDiv,rest,ds,q,xs++[high],[],[],cleanInner⟩ := rfl
  have h1 : run (5*n+2) ⟨.packDiv,rest,ds,q,xs++[high],[],[],cleanInner⟩ =
      ⟨.packetRead,rest,[],q,[],ds.reverse,words.reverse,cleanInner⟩ := by
    simpa only [List.append_nil] using packPhase xs ds h high rest q [] [] cleanInner
  have h2 : run (4*n+1) ⟨.packetRead,rest,[],q,[],ds.reverse,words.reverse,cleanInner⟩ =
      ⟨.divisorRead,rest,[],q,[],ds.reverse,[],{cleanInner with input := words}⟩ := by
    have hs := packetPhase words.reverse rest q ds.reverse cleanInner
    simpa only [List.length_reverse,hwords,List.reverse_reverse,
      show cleanInner.input=[] from rfl,List.append_nil,show 2*(2*n)=4*n by omega] using hs
  have h3 : run (2*n+1)
      ⟨.divisorRead,rest,[],q,[],ds.reverse,[],{cleanInner with input := words}⟩ =
      ⟨.launch,rest,ds,q,[],[],[],{cleanInner with input := words}⟩ := by
    simpa only [List.length_reverse,←hx,List.reverse_reverse,List.append_nil] using
      divisorPhase ds.reverse rest q [] {cleanInner with input := words}
  have h4 : run 1 ⟨.launch,rest,ds,q,[],[],[],{cleanInner with input := words}⟩ =
      ⟨.inner,rest,ds,q,[],[],[],ConditionalMachine.start words⟩ := rfl
  have h5 : run (7*n+4) ⟨.inner,rest,ds,q,[],[],[],ConditionalMachine.start words⟩ =
      ⟨.readFlag,rest,ds,q,[],[],[],{cleanInner with output := (!z.2)::picked}⟩ :=
    innerPhase xs ds rest ds q h
  have h6 :
      run 2 ⟨.readFlag,rest,ds,q,[],[],[],{cleanInner with output := (!z.2)::picked}⟩ =
        ⟨.payloadRead,rest,ds,(!z.2)::q,[],[],[],{cleanInner with output := picked}⟩ := rfl
  have h7 : run (2*n+1)
      ⟨.payloadRead,rest,ds,(!z.2)::q,[],[],[],{cleanInner with output := picked}⟩ =
      ⟨.remainderRead,rest,ds,(!z.2)::q,[],[],picked.reverse,cleanInner⟩ := by
    simpa only [hp,List.append_nil] using payloadPhase picked rest ((!z.2)::q) ds []
  have h8 : run (2*n+1)
      ⟨.remainderRead,rest,ds,(!z.2)::q,[],[],picked.reverse,cleanInner⟩ =
        digitState rest ds ((!z.2)::q) picked := by
    simpa only [List.length_reverse,hp,List.reverse_reverse,List.append_nil] using
      remainderPhase picked.reverse rest ((!z.2)::q) ds []
  have finished := join (join (join (join (join (join (join (join h0 h1) h2) h3) h4) h5) h6) h7) h8
  change run (roundPrice n) _=_
  unfold roundPrice
  rw [show 22*n+15=2+(5*n+2)+(4*n+1)+(2*n+1)+1+(7*n+4)+2+(2*n+1)+(2*n+1) by omega]
  exact finished

end Patience.Orders.Binary.DivisionMachine
