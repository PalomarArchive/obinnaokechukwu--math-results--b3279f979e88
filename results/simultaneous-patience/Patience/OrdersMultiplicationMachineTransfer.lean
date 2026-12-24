module
public import Patience.OrdersMultiplicationMachine

/-! # Physical stack transfers for one multiplication digit -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

open ConditionalMachine (interleave)

theorem packPhase (xs ds : List Bool) (h : xs.length=ds.length) (digit high : Bool)
    (rest save back : List Bool) (c : Inner) :
    run (5*xs.length+2) ⟨.packFactor digit,rest,ds,xs++[high],save,back,c⟩ =
      ⟨.packetRead,rest,[],[],ds.reverse++save,(interleave xs (ds.map (digit && ·))).reverse++back,c⟩ := by
  induction xs generalizing ds save back with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => simp at h
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 5*(xs.length+1)+2=5+(5*xs.length+2) by omega,run_add]
      change run (5*xs.length+2) ⟨.packFactor digit,rest,ds,xs++[high],d::save,(digit && d)::x::back,c⟩=_
      rw [ih ds h]
      simp [interleave,List.reverse_cons,List.append_assoc]

theorem packetPhase (xs rest save : List Bool) (c : Inner) :
    run (2*xs.length+1) ⟨.packetRead,rest,[],[],save,xs,c⟩ =
      ⟨.factorRead,rest,[],[],save,[],{c with input := xs.reverse++c.input}⟩ := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1)
      ⟨.packetRead,rest,[],[],save,bs,{c with input := b::c.input}⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem factorPhase (xs rest ds : List Bool) (c : Inner) :
    run (2*xs.length+1) ⟨.factorRead,rest,ds,[],xs,[],c⟩ =
      ⟨.launch,rest,xs.reverse++ds,[],[],[],c⟩ := by
  induction xs generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.factorRead,rest,b::ds,[],bs,[],c⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem payloadPhase (xs rest ds back : List Bool) :
    run (2*xs.length+1) ⟨.payloadRead,rest,ds,[],[],back,{cleanInner with output := xs}⟩ =
      ⟨.accumulatorRead,rest,ds,[],[],xs.reverse++back,cleanInner⟩ := by
  induction xs generalizing back with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1)
      ⟨.payloadRead,rest,ds,[],[],b::back,{cleanInner with output := bs}⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem accumulatorPhase (xs rest ds acc : List Bool) :
    run (2*xs.length+1) ⟨.accumulatorRead,rest,ds,acc,[],xs,cleanInner⟩ =
      digitState rest ds (xs.reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.accumulatorRead,rest,ds,b::acc,[],bs,cleanInner⟩=_
    rw [ih]
    simp [digitState,List.reverse_cons,List.append_assoc]

end Patience.Orders.Binary.MultiplicationMachine
