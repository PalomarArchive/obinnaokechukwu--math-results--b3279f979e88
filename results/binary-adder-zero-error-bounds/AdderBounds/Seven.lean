module

public import AdderBounds.Five

@[expose] public section

/-! # Seven-sender independent graph locations, digit recovery and shared offsets -/

noncomputable section
namespace AdderBounds.Graph.Config
variable {Ω E V R W I J : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
variable {A C Y : Type} [DecidableEq A] (T : Switch A Bool C Y)
variable (g : E → Edge V) (z : V → ℤ)
def multi (ρ : Ω ≃ I × E) (x : I → FlagBook g T.active) (y : I → ↥(scores g z))
    (c : Ω → C) (a : Ω) :=
  T.out ((x (ρ a).1).1 (ρ a).2,flags (x (ρ a).1) (ρ a).2,(y (ρ a).1).val (ρ a).2,c a)
theorem multi_decode (ρ : Ω ≃ I × E) (ht : T.Valid) (hs : T.score = bitZ)
    {x x' : I → FlagBook g T.active} {y y' : I → ↥(scores g z)} {c c' : Ω → C}
    (h : multi T g z ρ x y c = multi T g z ρ x' y' c') : x=x' ∧ y=y' ∧ c=c' := by
  have hc (i : I) : ((x i,y i,fun e => c (ρ.symm (i,e))) : T.Input g (scores g z)) =
      (x' i,y' i,fun e => c' (ρ.symm (i,e))) := by
    apply fair_decode g z ht hs
    funext e
    have h' := congrFun h (ρ.symm (i,e))
    simpa only [multi, ρ.apply_symm_apply, Switch.repeated, Switch.atEdge] using h'
  refine ⟨funext fun i => congrArg Prod.fst (hc i),
    funext fun i => congrArg (fun t => t.2.1) (hc i),?_⟩
  funext a
  obtain ⟨⟨i,e⟩,rfl⟩ := ρ.symm.surjective a
  exact congrFun (congrArg (fun t => t.2.2) (hc i)) e
variable (r : R → Edge W) (s : W → ℤ)
  (ρ : Ω × Bool ≃ I × E) (τ : Ω ≃ J × R)
abbrev SevenInput (Ω I J : Type) :=
  (I → FlagBook g digit.active) × ((Ω × Bool) → Fin 4) × (J → FlagBook r shared.active) ×
  (J → ↥(scores r s)) × (I → ↥(scores g z)) × ((Ω × Bool) → Bool) × ((Ω × Bool) → Bool)
def offset (c : J → FlagBook r shared.active) (d : J → ↥(scores r s)) (a : Ω × Bool) :=
  shift ((c (τ a.1).1).1 (τ a.1).2) (flags (c (τ a.1).1) (τ a.1).2)
    ((d (τ a.1).1).val (τ a.1).2) a.2
def sevenAux (x : SevenInput g z r s Ω I J) (a : Ω × Bool) : Aux 3 :=
  (x.2.1 a,x.2.2.2.2.2.1 a,x.2.2.2.2.2.2 a,offset r s τ x.2.2.1 x.2.2.2.1 a)
def sevenOut (x : SevenInput g z r s Ω I J) :=
  multi digit g z ρ x.1 x.2.2.2.2.1 (sevenAux g z r s τ x)

theorem seven_emits : Emits 7 (sevenOut g z r s ρ τ) := by
  have hg := Emits.one (fun (x : Ω × Bool → Bool) e => g7 (x e))
  have hf := hg.cons (fun (x : Ω × Bool → Bool) e => f7 (x e))
  have he := hf.cons (fun (x : I → ↥(scores g z)) e => e7 ((x (ρ e).1).val (ρ e).2))
  have hd := he.cons (fun (x : J → ↥(scores r s)) e _ =>
    d7 ((x (τ e.1).1).val (τ e.1).2) e.2)
  have hc := hd.cons (fun (x : J → FlagBook r shared.active) e _ =>
    c7 ((x (τ e.1).1).1 (τ e.1).2) (flags (x (τ e.1).1) (τ e.1).2) e.2)
  have hb := hc.cons (fun (x : Ω × Bool → Fin 4) e => b7 (x e))
  have ha := hb.cons (fun (x : I → FlagBook g digit.active) e =>
    a7 ((x (ρ e).1).1 (ρ e).2) (flags (x (ρ e).1) (ρ e).2))
  unfold sevenOut multi sevenAux offset shift digit
  simp only [Nat.add_assoc]
  exact ha

theorem seven_injective : Function.Injective (sevenOut g z r s ρ τ) := by
  intro x y h
  unfold sevenOut at h
  obtain ⟨ha,he,hu⟩ := multi_decode digit g z ρ digit_valid rfl h
  have hs : multi shared r s τ x.2.2.1 x.2.2.2.1 (fun _ => ()) =
      multi shared r s τ y.2.2.1 y.2.2.2.1 (fun _ => ()) := by
    funext a
    exact Prod.ext (congrArg (fun t => t.2.2.2) (congrFun hu (a,false)))
      (congrArg (fun t => t.2.2.2) (congrFun hu (a,true)))
  obtain ⟨hc,hd,_⟩ := multi_decode shared r s τ shared_valid rfl hs
  exact Prod.ext ha (Prod.ext (funext fun a => congrArg Prod.fst (congrFun hu a))
    (Prod.ext hc (Prod.ext hd (Prod.ext he
      (Prod.ext (funext fun a => congrArg (fun t => t.2.1) (congrFun hu a))
        (funext fun a => congrArg (fun t => t.2.2.1) (congrFun hu a)))))))
end AdderBounds.Graph.Config
