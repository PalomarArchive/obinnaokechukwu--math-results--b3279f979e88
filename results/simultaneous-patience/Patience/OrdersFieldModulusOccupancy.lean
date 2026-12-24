module
public import Patience.OrdersFieldModulusDrain

/-! # Actual nested modulus search occupancy growth
W, U, V have physical owners in the product subtree.  The split-degree
view borrows one unary fanout copy.  The outer selector's supplied
degree stays an external owner and is not charged in this potential.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldModulusDrainMachine

open Patience.Orders.FieldSearch

def wordsSize (c : ProductGateMachine.Config) : ℕ :=
  c.lookup.word.length+c.u.source.length+c.v.source.length

theorem source_fan_step (c : StackFanoutMachine.Config A) :
    (StackFanoutMachine.step c).source.length ≤ c.source.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all
  omega

theorem gate_words_step (c : ProductGateMachine.Config) :
    wordsSize (ProductGateMachine.step c)≤wordsSize c+1 := by
  have hu := source_fan_step c.u
  have hv := source_fan_step c.v
  have hw := FullFieldComparisonDrainMachine.lookup_word_step (ProductGateMachine.lookupView c)
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals simp_all [wordsSize,ProductGateMachine.convolutionWrite,ProductGateMachine.lookupWrite,
    ProductGateMachine.lookupView]
  all_goals omega

theorem scan_words_step (c : ProductScanMachine.Config) :
    wordsSize (ProductScanMachine.step c).gate≤wordsSize c.gate+1 := by
  have h := gate_words_step (ProductScanMachine.gateView c)
  generalize hp : c.phase=p
  cases p <;> simp only [ProductScanMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [wordsSize,ProductScanMachine.gateView,ProductScanMachine.gateWrite,ProductScanMachine.restart]
  all_goals omega

theorem iterator_buffers_step (c : TernaryIterator.Config) :
    (TernaryIterator.step c).word.length+(TernaryIterator.step c).work.length ≤
      c.word.length+c.work.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryIterator.step,hp]
  all_goals try split
  all_goals simp_all
  all_goals omega

def rowOcc (c : SplitFactorRowMachine.Config) : ℕ :=
  FieldProductScanDrainMachine.occupancy c.scan+wordsSize c.scan.gate+
    c.workW.length+c.workU.length+c.iterWork.length+c.out.length

theorem row_words_size (c : SplitFactorRowMachine.Config) :
    wordsSize c.scan.gate=(SplitFactorRowMachine.wordW c).length+(SplitFactorRowMachine.wordU c).length+
      (SplitFactorRowMachine.wordV c).length := rfl

theorem row_set_words_scan (c : SplitFactorRowMachine.Config) (w u v : List K) :
    FieldProductScanDrainMachine.occupancy (SplitFactorRowMachine.setWords c w u v).scan=
      FieldProductScanDrainMachine.occupancy c.scan := by
  simp only [FieldProductScanDrainMachine.occupancy,FieldProductScanBankMachine.localOccupancy,
    FieldProductGateDrainMachine.occupancy,FieldProductGateDrainMachine.fan,FieldProductGateDrainMachine.lookup,
    SplitFactorRowMachine.setWords]

theorem row_set_words_size (c : SplitFactorRowMachine.Config) (w u v : List K) :
    wordsSize (SplitFactorRowMachine.setWords c w u v).scan.gate=w.length+u.length+v.length := rfl

theorem row_restart_scan (c : ProductScanMachine.Config) :
    FieldProductScanDrainMachine.occupancy (SplitFactorRowMachine.restart c)=
      FieldProductScanDrainMachine.occupancy c := rfl

theorem row_occ_write (c : SplitFactorRowMachine.Config) (w u v : List K) :
    rowOcc (SplitFactorRowMachine.setWords c w u v)=
      FieldProductScanDrainMachine.occupancy c.scan+w.length+u.length+v.length+
        c.workW.length+c.workU.length+c.iterWork.length+c.out.length := by
  rw [rowOcc,row_set_words_size,row_set_words_scan]
  simp only [SplitFactorRowMachine.setWords]
  omega

theorem row_scan_update (c : ProductScanMachine.Config) (out : List Bool) :
    FieldProductScanDrainMachine.occupancy {c with out := out}+c.out.length =
      FieldProductScanDrainMachine.occupancy c+out.length := by
  simp only [FieldProductScanDrainMachine.occupancy,FieldProductScanBankMachine.localOccupancy]
  omega

theorem row_index_update (c : ProductScanMachine.Config) (src : List Unit) :
    FieldProductScanDrainMachine.occupancy {c with index := {c.index with source := src}}+
        c.index.source.length =
      FieldProductScanDrainMachine.occupancy c+src.length := by
  simp only [FieldProductScanDrainMachine.occupancy,FieldProductScanBankMachine.localOccupancy]
  omega

theorem row_words_split (c : SplitFactorRowMachine.Config) :
    rowOcc c=FieldProductScanDrainMachine.occupancy c.scan+
      (SplitFactorRowMachine.wordW c).length+(SplitFactorRowMachine.wordU c).length+
      (SplitFactorRowMachine.wordV c).length+c.workW.length+c.workU.length+
      c.iterWork.length+c.out.length := by
  simp only [rowOcc,row_words_size]
  omega

theorem row_candidate_update (c : SplitFactorRowMachine.Config) (t : TernaryIterator.Config) :
    rowOcc (SplitFactorRowMachine.iterWrite c t)=
      FieldProductScanDrainMachine.occupancy c.scan+(SplitFactorRowMachine.wordW c).length+
      (SplitFactorRowMachine.wordU c).length+t.word.length+c.workW.length+
      c.workU.length+t.work.length+c.out.length := by
  change FieldProductScanDrainMachine.occupancy (SplitFactorRowMachine.setWords c
      (SplitFactorRowMachine.wordW c) (SplitFactorRowMachine.wordU c) t.word).scan+
      wordsSize (SplitFactorRowMachine.setWords c (SplitFactorRowMachine.wordW c)
        (SplitFactorRowMachine.wordU c) t.word).scan.gate+
      c.workW.length+c.workU.length+t.work.length+c.out.length = _
  rw [row_set_words_scan,row_set_words_size]
  omega

set_option maxHeartbeats 700000 in
theorem row_occupancy_step (c : SplitFactorRowMachine.Config) :
    rowOcc (SplitFactorRowMachine.step c)≤rowOcc c+2 := by
  have hs := FieldProductScanDrainMachine.scan_occupancy_step c.scan
  have hw := scan_words_step c.scan
  have hi := iterator_buffers_step (SplitFactorRowMachine.iterView c)
  generalize hp : c.phase=p
  cases p <;> simp only [SplitFactorRowMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals try simp only [row_candidate_update]
  all_goals simp only [rowOcc,SplitFactorRowMachine.setW,SplitFactorRowMachine.setU,SplitFactorRowMachine.setV]
  all_goals try simp only [row_set_words_scan,row_set_words_size]
  all_goals try simp only [SplitFactorRowMachine.setWords]
  all_goals try simp only [row_restart_scan]
  all_goals simp only [row_words_size]
  all_goals simp only [SplitFactorRowMachine.wordW, SplitFactorRowMachine.wordU,
    SplitFactorRowMachine.wordV,wordsSize,List.length_cons,SplitFactorRowMachine.restart]
  all_goals simp only [SplitFactorRowMachine.iterView,SplitFactorRowMachine.wordV] at hi ⊢
  all_goals simp only [wordsSize] at hw
  all_goals try have h := congrArg List.length (by assumption : c.scan.out = _)
  all_goals try have h := congrArg List.length (by assumption : c.scan.index.source = _)
  all_goals try have h := congrArg List.length (by assumption : c.workW = _)
  all_goals try have h := congrArg List.length (by assumption : c.workU = _)
  all_goals try have h := congrArg List.length (by assumption : SplitFactorRowMachine.wordW c = _)
  all_goals try have h := congrArg List.length (by assumption : SplitFactorRowMachine.wordU c = _)
  all_goals try simp only [SplitFactorRowMachine.wordW,SplitFactorRowMachine.wordU,
    List.length_cons] at *
  all_goals try omega
  case h_2 =>
    rename_i bs he
    have h := row_scan_update c.scan bs
    omega
  case h_2 =>
    rename_i xs he
    have h := row_index_update c.scan xs
    dsimp only at h
    omega

def splitOcc (c : SplitDegreeMachine.Config) : ℕ := rowOcc c.row+c.work.length+c.out.length

theorem split_degree_nonincreasing (c : SplitDegreeMachine.Config) :
    (SplitDegreeMachine.step c).degree.length≤c.degree.length := by
  generalize hp : c.phase=p
  cases p <;> simp only [SplitDegreeMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [SplitDegreeMachine.setCandidate,SplitDegreeMachine.setResidual,SplitDegreeMachine.iterWrite]

theorem row_set_u (c : SplitFactorRowMachine.Config) (xs : List K) :
    rowOcc (SplitFactorRowMachine.setU c xs)+(SplitFactorRowMachine.wordU c).length=
      rowOcc c+xs.length := by
  rw [SplitFactorRowMachine.setU,row_occ_write,row_words_split c]
  omega

theorem row_set_v (c : SplitFactorRowMachine.Config) (xs : List K) :
    rowOcc (SplitFactorRowMachine.setV c xs)+(SplitFactorRowMachine.wordV c).length=
      rowOcc c+xs.length := by
  rw [SplitFactorRowMachine.setV,row_occ_write,row_words_split c]
  omega

theorem row_set_w (c : SplitFactorRowMachine.Config) (xs : List K) :
    rowOcc (SplitFactorRowMachine.setW c xs)+(SplitFactorRowMachine.wordW c).length=
      rowOcc c+xs.length := by
  rw [SplitFactorRowMachine.setW,row_occ_write,row_words_split c]
  omega

theorem row_out_update (c : SplitFactorRowMachine.Config) (bs : List Bool) :
    rowOcc {c with out:=bs}+c.out.length=rowOcc c+bs.length := by
  simp only [rowOcc]
  omega

theorem split_restart_row (c : SplitFactorRowMachine.Config) :
    rowOcc (SplitDegreeMachine.restart c)=rowOcc c := by
  have e : wordsSize (SplitFactorRowMachine.restart c.scan).gate=wordsSize c.scan.gate := rfl
  simp only [SplitDegreeMachine.restart,rowOcc,row_restart_scan,e]

theorem split_occupancy_step (c : SplitDegreeMachine.Config) :
    splitOcc (SplitDegreeMachine.step c)≤splitOcc c+2 := by
  have hr := row_occupancy_step c.row
  have hi := iterator_buffers_step (SplitDegreeMachine.iterView c)
  generalize hp : c.phase=p
  cases p <;> simp only [SplitDegreeMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp only [splitOcc,SplitDegreeMachine.iterWrite,SplitDegreeMachine.setCandidate,
    SplitDegreeMachine.setResidual,split_restart_row,List.length_cons]
  all_goals try omega
  case pushZero =>
    have hx := row_set_u c.row (0::SplitDegreeMachine.candidate c)
    simp only [SplitDegreeMachine.candidate,List.length_cons] at hx ⊢
    omega
  case h_2 =>
    rename_i bs he
    have h := row_out_update c.row bs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega
  case h_2 =>
    rename_i xs he
    have h := row_set_v c.row xs
    have hl := congrArg List.length he
    simp only [SplitDegreeMachine.residual,List.length_cons] at hl
    omega
  case h_3 =>
    have h := row_set_u c.row (TernaryIterator.step (SplitDegreeMachine.iterView c)).word
    simp only [SplitDegreeMachine.iterView,SplitDegreeMachine.candidate] at hi h ⊢
    omega

def degreeOcc (c : ModulusDegreeMachine.Config) : ℕ :=
  splitOcc c.split+FieldProductScanDrainMachine.fanAll c.index+
    c.remaining.length+c.scratch.length+c.out.length

theorem degree_alias_step (c : ModulusDegreeMachine.Config) :
    degreeOcc (ModulusDegreeMachine.splitWrite c (SplitDegreeMachine.step (ModulusDegreeMachine.splitView c)))≤
      degreeOcc c+2 := by
  have hs := split_occupancy_step (ModulusDegreeMachine.splitView c)
  have hd := split_degree_nonincreasing (ModulusDegreeMachine.splitView c)
  simp only [degreeOcc,ModulusDegreeMachine.splitWrite,ModulusDegreeMachine.splitView,splitOcc,
    FieldProductScanDrainMachine.fanAll,FieldProductGateDrainMachine.fan] at *
  omega

theorem degree_set_word (c : ModulusDegreeMachine.Config) (xs : List K) :
    degreeOcc (ModulusDegreeMachine.setWord c xs)+(ModulusDegreeMachine.word c).length=
      degreeOcc c+xs.length := by
  have h := row_set_w c.split.row xs
  simp only [degreeOcc,ModulusDegreeMachine.setWord,ModulusDegreeMachine.word,splitOcc]
  omega

theorem degree_set_residual (c : ModulusDegreeMachine.Config) (xs : List K) :
    degreeOcc (ModulusDegreeMachine.setResidual c xs)+(ModulusDegreeMachine.residual c).length=
      degreeOcc c+xs.length := by
  have h := row_set_u c.split.row xs
  simp only [degreeOcc,ModulusDegreeMachine.setResidual,ModulusDegreeMachine.residual,
    SplitDegreeMachine.setCandidate,SplitDegreeMachine.candidate,splitOcc]
  omega

theorem degree_restart_split (c : SplitDegreeMachine.Config) :
    splitOcc (ModulusDegreeMachine.restart c)=splitOcc c := by
  simp only [ModulusDegreeMachine.restart,splitOcc,split_restart_row]

theorem split_out_update (c : SplitDegreeMachine.Config) (bs : List Bool) :
    splitOcc {c with out:=bs}+c.out.length=splitOcc c+bs.length := by
  simp only [splitOcc]
  omega

theorem degree_occupancy_step (c : ModulusDegreeMachine.Config) :
    degreeOcc (ModulusDegreeMachine.step c)≤degreeOcc c+2 := by
  have hi := FieldProductScanDrainMachine.fan_all_step c.index
  generalize hp : c.phase=p
  cases p <;> simp only [ModulusDegreeMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals try exact degree_alias_step c
  all_goals simp only [degreeOcc,degree_restart_split,List.length_cons]
  all_goals try have h := congrArg List.length (by assumption : c.scratch = _)
  all_goals try have h := congrArg List.length (by assumption : c.remaining = _)
  all_goals try simp only [List.length_cons] at *
  all_goals try omega
  case h_2 =>
    rename_i xs he
    have h := degree_set_word c xs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    simp only [degreeOcc] at h
    omega
  case replace x =>
    have h := degree_set_word c (x::ModulusDegreeMachine.word c)
    simp only [degreeOcc,List.length_cons] at h
    omega
  case h_2 =>
    rename_i bs he
    have h := split_out_update c.split bs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega
  case h_2 =>
    rename_i xs he
    have h := degree_set_residual c xs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    simp only [degreeOcc] at h
    omega
  case advance =>
    simp only [FieldProductScanDrainMachine.fanAll,FieldProductGateDrainMachine.fan,List.length_cons]
    omega

theorem occ_split (c : CountedModulusMachine.Config) :
    occupancy c=degreeOcc c.scan+c.work.length+c.out.length := by
  simp only [occupancy,FieldModulusBankMachine.localOccupancy,sourceScan,degreeOcc,splitOcc,rowOcc,
    wordsSize,FieldProductScanDrainMachine.fanAll,FieldProductGateDrainMachine.fan]
  omega

theorem counted_degree_restart (c : ModulusDegreeMachine.Config) :
    degreeOcc (CountedModulusMachine.restart c)=degreeOcc c := rfl

theorem degree_out_update (c : ModulusDegreeMachine.Config) (bs : List Bool) :
    degreeOcc {c with out:=bs}+c.out.length=degreeOcc c+bs.length := by
  simp only [degreeOcc]
  omega

theorem degree_index_update (c : ModulusDegreeMachine.Config) (src : List Unit) :
    degreeOcc {c with index := {c.index with source := src}}+c.index.source.length=
      degreeOcc c+src.length := by
  simp only [degreeOcc,FieldProductScanDrainMachine.fanAll,FieldProductGateDrainMachine.fan]
  omega

theorem modulus_occupancy_step (c : CountedModulusMachine.Config) :
    occupancy (CountedModulusMachine.step c)≤occupancy c+2 := by
  have hd := degree_occupancy_step c.scan
  have hi := iterator_buffers_step (CountedModulusMachine.iterView c)
  generalize hp : c.phase=p
  cases p <;> simp only [CountedModulusMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp only [occ_split,CountedModulusMachine.setCandidate,CountedModulusMachine.iterWrite,
    counted_degree_restart,List.length_cons]
  all_goals try omega
  case pushZero =>
    have h := degree_set_word c.scan (0::CountedModulusMachine.candidate c)
    simp only [CountedModulusMachine.candidate,List.length_cons] at h ⊢
    omega
  case h_2 =>
    rename_i bs he
    have h := degree_out_update c.scan bs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega
  case h_2 =>
    rename_i xs he
    have h := degree_index_update c.scan xs
    dsimp only at h
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega
  case h_3 =>
    have h := degree_set_word c.scan (TernaryIterator.step (CountedModulusMachine.iterView c)).word
    simp only [CountedModulusMachine.iterView,CountedModulusMachine.candidate] at h hi ⊢
    omega

theorem modulus_occupancy_run (n : ℕ) (c : CountedModulusMachine.Config) :
    occupancy (CountedModulusMachine.run n c)≤occupancy c+2*n := by
  induction n generalizing c with
  | zero => simp only [CountedModulusMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [CountedModulusMachine.run]
    have h := ih (CountedModulusMachine.step c)
    have hs := modulus_occupancy_step c
    omega

theorem modulus_start_occupancy (d : List Unit) : occupancy (CountedModulusMachine.start d)=0 := rfl

theorem modulus_start_run_occupancy (n : ℕ) (d : List Unit) :
    occupancy (CountedModulusMachine.run n (CountedModulusMachine.start d))≤2*n := by
  simpa only [modulus_start_occupancy, Nat.zero_add] using
    modulus_occupancy_run n (CountedModulusMachine.start d)

end Patience.Orders.Query.FieldModulusDrainMachine
