module
public import OrdinalGraphEmbeddings.CutNecessity
public import OrdinalGraphEmbeddings.FullCuts
import all OrdinalGraphEmbeddings.CutNecessity
import all OrdinalGraphEmbeddings.FullCuts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! # Exact palette reduction for a fixed family of coordinate cuts. -/

public section
universe w
namespace OrdinalGraphEmbeddings

/-- The actual pullback on represented cuts, well-defined by admissibility. -/
@[expose] noncomputable def cutPullbackMap {r s : ℕ} {A : CutFamily r} {B : CutFamily s}
    (φ : Fin s → Fin r) (hφ : CutAdmissible A B φ) :
    {D // D ∈ A} → {D // D ∈ B} :=
  fun D => ⟨Classical.choose (hφ D.val D.property),
    (Classical.choose_spec (hφ D.val D.property)).1⟩

theorem cutPullbackMap_val {r s : ℕ} {A : CutFamily r} {B : CutFamily s}
    (φ : Fin s → Fin r) (hφ : CutAdmissible A B φ) (D : {D // D ∈ A}) :
    (cutPullbackMap φ hφ D).val.val = coordinateCutPullback φ D.val :=
  (Classical.choose_spec (hφ D.val D.property)).2

theorem coordinatePreimage_id {r : ℕ} (P : Finset (Fin r)) :
    coordinatePreimage id P = P := by
  classical
  ext x
  simp [coordinatePreimage]

theorem cutAdmissible_id {r : ℕ} (A : CutFamily r) : CutAdmissible A A id := by
  classical
  intro D hD
  refine ⟨D,hD,?_⟩
  rw [coordinateCutPullback, show coordinatePreimage (id : Fin r → Fin r) = id from funext coordinatePreimage_id]
  simp

theorem coordinatePreimage_comp {r s t : ℕ} (φ : Fin s → Fin r) (ψ : Fin t → Fin s)
    (P : Finset (Fin r)) :
    coordinatePreimage (φ ∘ ψ) P = coordinatePreimage ψ (coordinatePreimage φ P) := by
  classical
  ext x
  simp [coordinatePreimage]

theorem cutAdmissible_comp {r s t : ℕ} {A : CutFamily r} {B : CutFamily s}
    {C : CutFamily t} {φ : Fin s → Fin r} {ψ : Fin t → Fin s}
    (hφ : CutAdmissible A B φ) (hψ : CutAdmissible B C ψ) :
    CutAdmissible A C (φ ∘ ψ) := by
  classical
  intro D hD
  obtain ⟨E,hE,he⟩ := hφ D hD
  obtain ⟨F,hF,hf⟩ := hψ E hE
  refine ⟨F,hF,?_⟩
  rw [hf,coordinateCutPullback,he,coordinateCutPullback,Finset.image_image]
  rw [coordinateCutPullback]
  congr 1
  exact funext (fun P => (coordinatePreimage_comp φ ψ P).symm)

theorem cutPullbackMap_comp {r s t : ℕ} {A : CutFamily r} {B : CutFamily s}
    {C : CutFamily t} {φ : Fin s → Fin r} {ψ : Fin t → Fin s}
    (hφ : CutAdmissible A B φ) (hψ : CutAdmissible B C ψ) (D : {D // D ∈ A}) :
    cutPullbackMap (φ ∘ ψ) (cutAdmissible_comp hφ hψ) D =
      cutPullbackMap ψ hψ (cutPullbackMap φ hφ D) := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  rw [cutPullbackMap_val,cutPullbackMap_val]
  unfold coordinateCutPullback
  rw [cutPullbackMap_val,coordinateCutPullback,Finset.image_image]
  congr 1
  exact funext (coordinatePreimage_comp φ ψ)

/-- Cardinality of the image of the actual admissible self-map. -/
noncomputable def selfCutImage {r : ℕ} (A : CutFamily r) (φ : Fin r → Fin r)
    (hφ : CutAdmissible A A φ) : Finset {D // D ∈ A} := by
  classical
  exact Finset.univ.image (cutPullbackMap φ hφ)

/-- The least number of distinct cuts surviving an admissible self-reselection. -/
theorem selfCutImage_exists {r : ℕ} (A : CutFamily r) :
    ∃ p, ∃ φ : Fin r → Fin r, ∃ hφ : CutAdmissible A A φ,
      (selfCutImage A φ hφ).card = p :=
  ⟨_,id,cutAdmissible_id A,rfl⟩

noncomputable def selfCutMinimum {r : ℕ} (A : CutFamily r) : ℕ := by
  classical
  exact Nat.find (selfCutImage_exists A)

theorem selfCutMinimum_exists {r : ℕ} (A : CutFamily r) :
    ∃ φ : Fin r → Fin r, ∃ hφ : CutAdmissible A A φ,
      (selfCutImage A φ hφ).card = selfCutMinimum A := by
  classical
  exact Nat.find_spec (selfCutImage_exists A)

theorem selfCutMinimum_le {r : ℕ} (A : CutFamily r) (φ : Fin r → Fin r)
    (hφ : CutAdmissible A A φ) : selfCutMinimum A ≤ (selfCutImage A φ hφ).card := by
  classical
  exact Nat.find_min' (selfCutImage_exists A) ⟨φ,hφ,rfl⟩

/-- A minimum-image map sends the image of every admissible map onto its entire image. -/
theorem minimalSelfCut_comp_image {r : ℕ} {A : CutFamily r}
    {e f : Fin r → Fin r} (he : CutAdmissible A A e) (hf : CutAdmissible A A f)
    (hmin : (selfCutImage A e he).card = selfCutMinimum A) :
    (selfCutImage A f hf).image (cutPullbackMap e he) = selfCutImage A e he := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · simp only [selfCutImage]
    exact Finset.image_subset_image (Finset.subset_univ _)
  · have h := selfCutMinimum_le A (f ∘ e) (cutAdmissible_comp hf he)
    rw [← hmin] at h
    convert h using 1
    simp only [selfCutImage,Finset.image_image]
    rw [show cutPullbackMap e he ∘ cutPullbackMap f hf =
      cutPullbackMap (f ∘ e) (cutAdmissible_comp hf he) from
        funext (fun D => (cutPullbackMap_comp hf he D).symm)]

/-- The sharp threshold for every positive finite palette on the same cut family. -/
theorem selfCutTableCondition_iff {r q d : ℕ} (A : CutFamily r) (hq : 0 < q) :
    CutTableCondition A A (Fin q) d ↔ min q (selfCutMinimum A) ≤ d := by
  classical
  obtain ⟨e,he,hmin⟩ := selfCutMinimum_exists A
  let E := selfCutImage A e he
  constructor
  · intro table
    let m := min q (selfCutMinimum A)
    have hm : m ≤ E.card := by simpa only [E,hmin] using min_le_right q (selfCutMinimum A)
    let pick : Fin m ↪ E :=
      (Fin.castLEEmb hm).trans (E.equivFin.symm.toEmbedding)
    let color (X : {D // D ∈ A}) : Fin q :=
      if h : ∃ i : Fin m, (pick i).val = cutPullbackMap e he X then
        Fin.castLE (min_le_left _ _) (Classical.choose h)
      else ⟨0,hq⟩
    obtain ⟨f,hf,palette,hcard,hcolors⟩ := table color
    have hfull := minimalSelfCut_comp_image he hf hmin
    have contains (i : Fin m) : Fin.castLE (min_le_left q (selfCutMinimum A)) i ∈ palette := by
      have hi : (pick i).val ∈ E := (pick i).property
      change (pick i).val ∈ selfCutImage A e he at hi
      rw [← hfull] at hi
      obtain ⟨X,hX,hEq⟩ := Finset.mem_image.mp hi
      obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hX
      have harg : ∃ j : Fin m, (pick j).val = cutPullbackMap e he (cutPullbackMap f hf D) :=
        ⟨i,hEq.symm⟩
      have hchoose : Classical.choose harg = i := by
        apply pick.injective
        apply Subtype.ext
        exact (Classical.choose_spec harg).trans hEq
      have hc := hcolors D (cutPullbackMap f hf D) (cutPullbackMap_val f hf D)
      simpa only [color,dite_eq_left harg,hchoose] using hc
    have hsub : Finset.univ.map (Fin.castLEEmb (min_le_left q (selfCutMinimum A))) ⊆ palette := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact contains i
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hh
    exact hh.trans hcard
  · intro lower color
    let palette := E.image color
    have hqbound : palette.card ≤ q := by
      simpa using (Finset.card_le_univ palette)
    have hpbound : palette.card ≤ selfCutMinimum A := by
      exact (Finset.card_image_le (s := E) (f := color)).trans_eq hmin
    refine ⟨e,he,palette,(le_min hqbound hpbound).trans lower,?_⟩
    intro D F hF
    have hEq : F = cutPullbackMap e he D :=
      Subtype.ext (Subtype.ext (hF.trans (cutPullbackMap_val e he D).symm))
    rw [hEq]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨D,Finset.mem_univ _,rfl⟩,rfl⟩

/-- Two coordinates disagree across every allowed cut. -/
def AlwaysSeparated {r : ℕ} (A : CutFamily r) (i j : Fin r) : Prop :=
  ∀ D ∈ A, ∀ P ∈ D.val, (i ∈ P ↔ j ∉ P)

private theorem cutSide_complement_mem {r : ℕ} (D : CoordinateCut r)
    {P : Finset (Fin r)} (hP : P ∈ D.val) : Pᶜ ∈ D.val := by
  obtain ⟨S,_,_,hD⟩ := D.property
  rw [hD] at hP ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton] at hP ⊢
  rcases hP with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl _)

/-- In a nonempty cut family, minimum image one exactly means a common separated pair. -/
theorem selfCutMinimum_eq_one_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    selfCutMinimum A = 1 ↔ ∃ i j : Fin r, AlwaysSeparated A i j := by
  classical
  obtain ⟨D₀,hD₀⟩ := hA
  constructor
  · intro h
    obtain ⟨e,he,hmin⟩ := selfCutMinimum_exists A
    have hcard : (selfCutImage A e he).card = 1 := hmin.trans h
    obtain ⟨E,hE⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨S,hS,hSc,hSides⟩ := E.val.property
    obtain ⟨i,hi⟩ := hS
    obtain ⟨j,hj⟩ := hSc
    refine ⟨e i,e j,?_⟩
    intro D hD P hP
    have hmem : cutPullbackMap e he ⟨D,hD⟩ ∈ selfCutImage A e he :=
      Finset.mem_image.mpr ⟨⟨D,hD⟩,Finset.mem_univ _,rfl⟩
    have hEq := Finset.mem_singleton.mp (hE ▸ hmem)
    have hval := cutPullbackMap_val e he ⟨D,hD⟩
    rw [hEq,hSides] at hval
    have hpm : coordinatePreimage e P ∈ ({S,Sᶜ} : Finset (Finset (Fin r))) :=
      hval.symm ▸ Finset.mem_image.mpr ⟨P,hP,rfl⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hpm
    have mem (x : Fin r) : x ∈ coordinatePreimage e P ↔ e x ∈ P := by
      simp [coordinatePreimage]
    rw [← mem i,← mem j]
    rcases hpm with hpm | hpm
    · rw [hpm]
      simp [hi,Finset.mem_compl.mp hj]
    · rw [hpm]
      simp [hi,Finset.mem_compl.mp hj]
  · rintro ⟨i,j,hij⟩
    obtain ⟨S,hS,hSc,hSides⟩ := D₀.property
    let e (x : Fin r) := if x ∈ S then i else j
    have pairs (D : CoordinateCut r) (hD : D ∈ A) :
        coordinateCutPullback e D = D₀.val := by
      obtain ⟨P,hP,hPc,hPval⟩ := D.property
      have hmem : P ∈ D.val := by rw [hPval]; simp
      have ht := hij D hD P hmem
      have hpre : coordinatePreimage e P = if i ∈ P then S else Sᶜ := by
        ext x
        by_cases hi : i ∈ P
        · have hj := ht.mp hi
          by_cases hx : x ∈ S <;> simp [coordinatePreimage,e,hi,hj,hx]
        · have hj : j ∈ P := not_not.mp (mt ht.mpr hi)
          by_cases hx : x ∈ S <;> simp [coordinatePreimage,e,hi,hj,hx]
      have hd : D = coordinateCutOfSide P hP hPc := Subtype.ext hPval
      rw [hd,coordinateCutPullback_ofSide,hpre,hSides]
      by_cases hi : i ∈ P
      · simp [hi]
      · simp only [hi,ite_false,compl_compl]
        exact Finset.pair_comm _ _
    have he : CutAdmissible A A e := fun D hD => ⟨D₀,hD₀,(pairs D hD).symm⟩
    have hconstant (D : {D // D ∈ A}) : cutPullbackMap e he D = ⟨D₀,hD₀⟩ :=
      Subtype.ext (Subtype.ext ((cutPullbackMap_val e he D).trans (pairs D.val D.property)))
    have hsingleton : selfCutImage A e he = {⟨D₀,hD₀⟩} := by
      ext D
      simp only [selfCutImage,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨X,rfl⟩
        exact hconstant X
      · intro h
        exact ⟨⟨D₀,hD₀⟩,(hconstant _).trans h.symm⟩
    have hle := selfCutMinimum_le A e he
    rw [hsingleton,Finset.card_singleton] at hle
    obtain ⟨f,hf,hmin⟩ := selfCutMinimum_exists A
    have hne : (selfCutImage A f hf).Nonempty :=
      ⟨_,Finset.mem_image.mpr ⟨⟨D₀,hD₀⟩,Finset.mem_univ _,rfl⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega

/-- A genuine two-coordinate cut has only one possibility. -/
theorem coordinateCut_two_unique (D E : CoordinateCut 2) : D = E := by
  classical
  let e := coordinateCutEquivNonempty 1 (Fin.last 1)
  apply e.injective
  apply Subtype.ext
  have univ_of_nonempty (U : NonemptySubsets 1) : U.val = Finset.univ := by
    obtain ⟨x,hx⟩ := U.property
    ext y
    have he : y = x := Subsingleton.elim _ _
    exact ⟨fun _ => Finset.mem_univ _,fun _ => he.symm ▸ hx⟩
  rw [univ_of_nonempty (e D),univ_of_nonempty (e E)]

theorem fullCutTwo_table (Q : Type w) : CutTableCondition (fullCoordinateCuts 2)
    (fullCoordinateCuts 2) Q 1 := by
  classical
  intro c
  obtain ⟨D,hD⟩ := fullCoordinateCuts_nonempty (r := 2) (by decide)
  refine ⟨id,cutAdmissible_id _,{c ⟨D,hD⟩},by simp,?_⟩
  intro _ E _
  have hEq : E = ⟨D,hD⟩ := Subtype.ext (coordinateCut_two_unique E.val D)
  simp [hEq]

/-- A common separated pair permits the two original orders to be retained. -/
theorem alwaysSeparated_to_two {r : ℕ} {A : CutFamily r} {i j : Fin r}
    (hij : AlwaysSeparated A i j) : ∃ φ : Fin 2 → Fin r,
      CutAdmissible A (fullCoordinateCuts 2) φ := by
  classical
  let φ (x : Fin 2) := if x = 0 then i else j
  refine ⟨φ,?_⟩
  intro D hD
  obtain ⟨P,hP,hPc,hVal⟩ := D.property
  have hmem : P ∈ D.val := by rw [hVal]; simp
  have ht := hij D hD P hmem
  have hS : (coordinatePreimage φ P).Nonempty := by
    by_cases hi : i ∈ P
    · exact ⟨0,by simp [coordinatePreimage,φ,hi]⟩
    · have hj : j ∈ P := not_not.mp (mt ht.mpr hi)
      exact ⟨1,by simp [coordinatePreimage,φ,hj]⟩
  have hSc : (coordinatePreimage φ P)ᶜ.Nonempty := by
    by_cases hi : i ∈ P
    · have hj := ht.mp hi
      exact ⟨1,by simp [coordinatePreimage,φ,hj]⟩
    · exact ⟨0,by simp [coordinatePreimage,φ,hi]⟩
  let E := coordinateCutOfSide (coordinatePreimage φ P) hS hSc
  have hd : D = coordinateCutOfSide P hP hPc := Subtype.ext hVal
  refine ⟨E,mem_fullCoordinateCuts E,?_⟩
  rw [hd,coordinateCutPullback_ofSide]
  rfl

/-- Repeating the two well-orders on the sides of one fixed cut realizes the family. -/
theorem two_to_nonemptyFamily {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    ∃ φ : Fin r → Fin 2, CutAdmissible (fullCoordinateCuts 2) A φ := by
  classical
  obtain ⟨D,hD⟩ := hA
  obtain ⟨P,hP,hPc,hVal⟩ := D.property
  let φ (x : Fin r) : Fin 2 := if x ∈ P then 0 else 1
  let S : Finset (Fin 2) := {0}
  have hS : S.Nonempty := by simp [S]
  have hSc : Sᶜ.Nonempty := ⟨1,by simp [S]⟩
  refine ⟨φ,?_⟩
  intro E _
  refine ⟨D,hD,?_⟩
  rw [coordinateCut_two_unique E (coordinateCutOfSide S hS hSc),
    coordinateCutPullback_ofSide,hVal]
  have hpre : coordinatePreimage φ S = P := by
    ext x
    by_cases hx : x ∈ P <;> simp [coordinatePreimage,φ,S,hx]
  rw [hpre]

/-- For a common separated pair the represented graph class is exactly the two-order class. -/
theorem alwaysSeparated_cutClass_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    {i j : Fin r} (hij : AlwaysSeparated A i j) {V : Type*} (G : SimpleGraph V) :
    InCutClass G A ↔ InCutClass G (fullCoordinateCuts 2) := by
  obtain ⟨φ,hφ⟩ := alwaysSeparated_to_two hij
  obtain ⟨ψ,hψ⟩ := two_to_nonemptyFamily hA
  exact ⟨fun h => inCutClass_of_admissible h hφ, fun h => inCutClass_of_admissible h hψ⟩

/-- There are precisely 2^n - 1 unordered genuine cuts in n+1 coordinates. -/
theorem fullCoordinateCuts_card (n : ℕ) :
    (fullCoordinateCuts (n+1)).card = 2^n - 1 := by
  classical
  let _ := Fintype.ofFinite (CoordinateCut (n+1))
  have hCard := Fintype.card_congr (coordinateCutEquivNonempty n (Fin.last n))
  change Fintype.card (CoordinateCut (n+1)) = _ at hCard
  rw [fullCoordinateCuts,Finset.card_univ,hCard,Fintype.card_subtype]
  have hFilter : (Finset.univ.filter (fun U : Finset (Fin n) => U.Nonempty)) =
      Finset.univ.erase ∅ := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,Finset.ne_empty_iff_nonempty,and_true]
  rw [hFilter,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_finset,Fintype.card_fin]

theorem cutPullbackMap_injective_of_surjective {r s : ℕ}
    {A : CutFamily r} {B : CutFamily s} {φ : Fin s → Fin r}
    (hφ : CutAdmissible A B φ) (honto : Function.Surjective φ) :
    Function.Injective (cutPullbackMap φ hφ) := by
  classical
  have preInj : Function.Injective (coordinatePreimage φ) := by
    intro P Q h
    ext p
    obtain ⟨x,rfl⟩ := honto p
    have hh := congrArg (fun U : Finset (Fin s) => x ∈ U) h
    simpa [coordinatePreimage] using Iff.of_eq hh
  intro D E h
  apply Subtype.ext
  apply Subtype.ext
  have hv := congrArg (fun X : {D // D ∈ B} => X.val.val) h
  rw [cutPullbackMap_val,cutPullbackMap_val] at hv
  exact (Finset.image_injective preInj) hv

/-- With a distinct colour available for every host cut the exact table threshold is
the number of guest cuts. No finite-cardinality assumption on the palette is needed. -/
theorem fullCutTableCondition_injectivePalette {r s d : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    {Q : Type w} (e : {D // D ∈ fullCoordinateCuts s} ↪ Q) :
    CutTableCondition (fullCoordinateCuts r) (fullCoordinateCuts s) Q d ↔
      (fullCoordinateCuts r).card ≤ d := by
  classical
  constructor
  · intro table
    obtain ⟨φ,hφ,palette,hcard,hcolors⟩ := table e
    have honto := (fullCut_admissible_iff_surjective hr φ).mp hφ
    let f := e ∘ cutPullbackMap φ hφ
    have hf : Function.Injective f := e.injective.comp (cutPullbackMap_injective_of_surjective hφ honto)
    have hsub : Finset.univ.image f ⊆ palette := by
      intro x hx
      obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hx
      exact hcolors D (cutPullbackMap φ hφ D) (cutPullbackMap_val φ hφ D)
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe] at h
    exact h.trans hcard
  · intro hd c
    let φ (i : Fin s) : Fin r := if h : i.val < r then ⟨i.val,h⟩ else ⟨0,by omega⟩
    have honto : Function.Surjective φ := by
      intro i
      exact ⟨Fin.castLE hrs i,by simp [φ,i.isLt]⟩
    have hφ := (fullCut_admissible_iff_surjective hr φ).mpr honto
    let f := c ∘ cutPullbackMap φ hφ
    let palette := Finset.univ.image f
    have hh : palette.card ≤ (fullCoordinateCuts r).card := by
      exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,Fintype.card_coe])
    refine ⟨φ,hφ,palette,hh.trans hd,?_⟩
    intro D E hE
    have hEq : E = cutPullbackMap φ hφ D :=
      Subtype.ext (Subtype.ext (hE.trans (cutPullbackMap_val φ hφ D).symm))
    rw [hEq]
    exact Finset.mem_image.mpr ⟨D,Finset.mem_univ _,rfl⟩

/-- Arbitrary palettes with at least p available colours have exact threshold p. -/
theorem selfCutTableCondition_of_largePalette {r d : ℕ} (A : CutFamily r)
    {Q : Type w} (embed : Fin (selfCutMinimum A) ↪ Q) :
    CutTableCondition A A Q d ↔ selfCutMinimum A ≤ d := by
  classical
  obtain ⟨e,he,hmin⟩ := selfCutMinimum_exists A
  let E := selfCutImage A e he
  let pick : E ≃ Fin (selfCutMinimum A) := E.equivFin.trans (finCongr hmin)
  constructor
  · intro table
    let color (X : {D // D ∈ A}) : Q :=
      embed (pick ⟨cutPullbackMap e he X,Finset.mem_image.mpr ⟨X,Finset.mem_univ _,rfl⟩⟩)
    obtain ⟨f,hf,palette,hcard,hcolors⟩ := table color
    have hfull := minimalSelfCut_comp_image he hf hmin
    have hsub : Finset.univ.map embed ⊆ palette := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      have hi : (pick.symm i).val ∈ E := (pick.symm i).property
      change (pick.symm i).val ∈ selfCutImage A e he at hi
      rw [← hfull] at hi
      obtain ⟨X,hX,hEq⟩ := Finset.mem_image.mp hi
      obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hX
      have heq : (⟨cutPullbackMap e he (cutPullbackMap f hf D),
        Finset.mem_image.mpr ⟨cutPullbackMap f hf D,Finset.mem_univ _,rfl⟩⟩ : E) =
          pick.symm i := Subtype.ext hEq
      have hc := hcolors D (cutPullbackMap f hf D) (cutPullbackMap_val f hf D)
      change embed (pick _) ∈ palette at hc
      rwa [heq,Equiv.apply_symm_apply] at hc
    have h := Finset.card_le_card hsub
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans hcard
  · intro hd color
    refine ⟨e,he,E.image color,?_ ,?_⟩
    · exact Finset.card_image_le.trans (hmin.le.trans hd)
    · intro D F hF
      have hEq : F = cutPullbackMap e he D :=
        Subtype.ext (Subtype.ext (hF.trans (cutPullbackMap_val e he D).symm))
      rw [hEq]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨D,Finset.mem_univ _,rfl⟩,rfl⟩

/-- The fixed-family formula for any infinite palette. -/
theorem selfCutTableCondition_infinitePalette {r d : ℕ} (A : CutFamily r)
    (Q : Type w) [Infinite Q] :
    CutTableCondition A A Q d ↔ selfCutMinimum A ≤ d :=
  selfCutTableCondition_of_largePalette A
    ((⟨Fin.val,Fin.val_injective⟩ : Fin (selfCutMinimum A) ↪ ℕ).trans (Infinite.natEmbedding Q))

/-- The finite table test is invariant under change of names of the colours. -/
theorem cutTableCondition_equivPalette {r s d : ℕ} (A : CutFamily r) (B : CutFamily s)
    {Q : Type w} {Q' : Type*} (e : Q ≃ Q') :
    CutTableCondition A B Q d ↔ CutTableCondition A B Q' d := by
  classical
  constructor
  · intro table c
    obtain ⟨φ,hφ,palette,hcard,hcolors⟩ := table (e.symm ∘ c)
    refine ⟨φ,hφ,palette.image e,Finset.card_image_le.trans hcard,?_⟩
    intro D E hE
    exact Finset.mem_image.mpr ⟨e.symm (c E),hcolors D E hE,e.apply_symm_apply _⟩
  · intro table c
    obtain ⟨φ,hφ,palette,hcard,hcolors⟩ := table (e ∘ c)
    refine ⟨φ,hφ,palette.image e.symm,Finset.card_image_le.trans hcard,?_⟩
    intro D E hE
    exact Finset.mem_image.mpr ⟨e (c E),hcolors D E hE,e.symm_apply_apply _⟩

/-- Finite palettes with arbitrary colour types have the same exact minimum. -/
theorem selfCutTableCondition_finitePalette {r d : ℕ} (A : CutFamily r)
    (Q : Type w) [Fintype Q] [Nonempty Q] :
    CutTableCondition A A Q d ↔ min (Fintype.card Q) (selfCutMinimum A) ≤ d :=
  (cutTableCondition_equivPalette A A (Fintype.equivFin Q)).trans
    (selfCutTableCondition_iff A Fintype.card_pos)

end OrdinalGraphEmbeddings
