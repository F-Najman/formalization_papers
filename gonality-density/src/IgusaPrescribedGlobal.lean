import IgusaPrescribedGeneric
import IgusaPrescribedSameCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-! # The prescribed pairing and specialization on an actual full-level component -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaTameAction IgusaTameForgetOne IgusaTameComponents
open IgusaTameCuspInertia IgusaMarkedTower IgusaGenericComponent NajmanSupersingular

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Classical.decEq

variable {K : Type} [Field K] {N : ℕ} [NeZero N]
    (hN : (N : K) ≠ 0) (h3 : 3 ≤ N)

private abbrev X := fullLevelScheme K N
private abbrev baseMap := (fullLevelSchemeOver K N hN h3).hom
private abbrev Comp (x : X (K := K) (N := N)) := component K N hN h3 x
private abbrev Cι (x : X (K := K) (N := N)) := componentInclusion K N hN h3 x

private abbrev modelOver {A : Type} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ Spec (.of K)) := EllObj.mk _ b W.toEllipticCurveGeom

private abbrev Marking := (ModuliProblem.gamma (Spec (.of K)) N)

/-- The universal level family pulled back to the spectrum of a local ring
has an elliptic Weierstrass equation carrying the pulled-back marking. -/
theorem exists_equation_at_local_fullLevel {A : Type} [CommRing A] [IsLocalRing A]
    (a : Spec (.of A) ⟶ X (K := K) (N := N)) :
    ∃ (W : WeierstrassCurve A) (hW : W.IsElliptic),
      letI := hW
      ∃ (α : (Marking (K := K) (N := N)).obj (op (modelOver W (a ≫ baseMap hN h3)))),
        classifyFullLevel α = a := by
  let U := universalFamily K N hN h3
  let E := U.baseChangeFunctor.obj (Over.mk a)
  let q := U.baseChangeFunctorHom (Over.mk a)
  obtain ⟨W, hW, e, he, h₀⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let : W.IsElliptic := hW
  let k : modelOver W (a ≫ baseMap hN h3) ⟶ E :=
    { base := 𝟙 _
      base_structureMap := by
        change 𝟙 _ ≫ a ≫ U.structureMap = _
        rw [Category.id_comp, universalFamily_structureMap]
      total := e.hom
      isPullback := by
        change IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap (𝟙 _)
        exact IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 _)
          ⟨he.trans (Category.comp_id _).symm⟩
      zero_total := h₀.trans (Category.id_comp _).symm }
  let α := (Marking (K := K) (N := N)).map (k ≫ q).op (universalMark K N hN h3)
  refine ⟨W, hW, α, ?_⟩
  rw [classifyFullLevel_map, classify_universalMark]
  change (𝟙 _ ≫ a) ≫ 𝟙 _ = a
  simp

/-- The good-reduction ring at a closed point of the actual component is a DVR. -/
theorem component_stalk_isDVR (x : X (K := K) (N := N)) (z : Comp hN h3 x)
    (hz : IsClosed ({z} : Set (Comp hN h3 x))) :
    IsDiscreteValuationRing ((Comp hN h3 x).presheaf.stalk z) := by
  let f := Cι hN h3 x ≫ baseMap hN h3
  let : (Comp hN h3 x).Over (Spec (.of K)) := ⟨f⟩
  let : SmoothOfRelativeDimension 1 f := component_smooth K N hN h3 x
  let : Smooth ((Comp hN h3 x) ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 f
  let w : CodimensionOnePoint (Comp hN h3 x) :=
    ⟨z, coheight_eq_of_isClosed_of_smoothOfRelativeDimension f hz⟩
  exact isDiscreteValuationRing_stalk_of_smooth K w

/-- Coefficient change of a pointed Weierstrass model, as a cartesian
morphism of elliptic families. -/
def localWeierstrassBaseChange {A B : Type} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) [W.IsElliptic]
    (b : Spec (.of A) ⟶ Spec (.of K)) (φ : A →+* B) :
    modelOver (W.map φ) (Spec.map (CommRingCat.ofHom φ) ≫ b) ⟶ modelOver W b where
  base := Spec.map (CommRingCat.ofHom φ)
  base_structureMap := rfl
  total := (W.map φ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange φ ≫
    W.toEllipticCurveGeomIso.inv
  isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ

/-- Restrict a full marking on a Weierstrass equation to a coefficient change. -/
def localMarkBaseChange {A B : Type} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ Spec (.of K))
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b))) (φ : A →+* B) :
    (Marking (K := K) (N := N)).obj (op (modelOver (W.map φ)
      (Spec.map (CommRingCat.ofHom φ) ≫ b))) :=
  (Marking (K := K) (N := N)).map (localWeierstrassBaseChange W b φ).op α

/-- The classifying map of the restricted marking is the restriction of the
classifying map of the original marking. -/
theorem classify_localMarkBaseChange {A B : Type} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) [W.IsElliptic] (b : Spec (.of A) ⟶ Spec (.of K))
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b))) (φ : A →+* B) :
    classifyFullLevel (localMarkBaseChange W b α φ) =
      Spec.map (CommRingCat.ofHom φ) ≫ classifyFullLevel α :=
  classifyFullLevel_map _ _

/-- Both the generic marking and the residue-field marking on the actual
component come from a single good Weierstrass equation on the local ring.
At a closed point the local ring is the DVR in `component_stalk_isDVR`. -/
theorem exists_component_stalk_markings (x : X (K := K) (N := N)) (z : Comp hN h3 x) :
    let C := Comp hN h3 x
    let A := C.presheaf.stalk z
    let a := C.fromSpecStalk z ≫ Cι hN h3 x
    ∃ (W : WeierstrassCurve A) (hW : W.IsElliptic),
      letI := hW
      ∃ (α : (Marking (K := K) (N := N)).obj (op (modelOver W (a ≫ baseMap hN h3)))),
        classifyFullLevel α = a ∧
        classifyFullLevel (localMarkBaseChange W (a ≫ baseMap hN h3) α
          (algebraMap A C.functionField)) =
          C.fromSpecStalk (genericPoint C) ≫ Cι hN h3 x ∧
        classifyFullLevel (localMarkBaseChange W (a ≫ baseMap hN h3) α
          (C.residue z).hom) =
          C.fromSpecResidueField z ≫ Cι hN h3 x := by
  dsimp only
  let C := Comp hN h3 x
  let a := C.fromSpecStalk z ≫ Cι hN h3 x
  obtain ⟨W, hW, α, hα⟩ := exists_equation_at_local_fullLevel hN h3 (A := C.presheaf.stalk z) a
  let : W.IsElliptic := hW
  refine ⟨W, hW, α, hα, ?_, ?_⟩
  · rw [classify_localMarkBaseChange, hα, ← Category.assoc]
    congr 1
    exact C.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec C).specializes trivial)
  · rw [classify_localMarkBaseChange, hα, ← Category.assoc]
    rfl

section FieldPresentation

variable {F : Type} [Field F] [IsSepClosed F]

private def absoluteMark (W : WeierstrassCurve F) [W.IsElliptic]
    (b : Spec (.of F) ⟶ Spec (.of K))
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b))) :
    (Marking (K := F) (N := N)).obj (op (weierstrassEllObj W)) :=
  (ModuliProblem.gammaEquiv (weierstrassEllObj W)).symm
    (ModuliProblem.gammaEquiv (modelOver W b) α)

/-- The Weil pairing for a field-valued Weierstrass presentation whose
structural map to the ground field is arbitrary. -/
def markedFieldWeilValue (W : WeierstrassCurve F) [W.IsElliptic]
    (b : Spec (.of F) ⟶ Spec (.of K)) (hF : (N : F) ≠ 0)
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b))) :
    Additive (rootsOfUnity N F) :=
  fullLevelWeilPairing W N hF (absoluteMark W b α)

include hN h3 in
/-- Two presentations of the same field-valued moduli point have the same
field-level Weil pairing. -/
theorem markedFieldWeilValue_eq_of_classify_eq {W V : WeierstrassCurve F}
    [W.IsElliptic] [V.IsElliptic]
    (b c : Spec (.of F) ⟶ Spec (.of K)) (hF : (N : F) ≠ 0)
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b)))
    (β : (Marking (K := K) (N := N)).obj (op (modelOver V c)))
    (hclass : classifyFullLevel α = classifyFullLevel β) :
    markedFieldWeilValue W b hF α = markedFieldWeilValue V c hF β := by
  let U := universalFamily K N hN h3
  let u := universalMark K N hN h3
  let μ := Marking (K := K) (N := N)
  let f := (existsUnique_universalFamily K N hN h3 α).exists.choose
  let j := (existsUnique_universalFamily K N hN h3 β).exists.choose
  have hf : f.base = classifyFullLevel α ∧ μ.map f.op u = α :=
    (existsUnique_universalFamily K N hN h3 α).exists.choose_spec
  have hj : j.base = classifyFullLevel β ∧ μ.map j.op u = β :=
    (existsUnique_universalFamily K N hN h3 β).exists.choose_spec
  have hb : (𝟙 (Spec (.of F))) ≫ j.base = f.base :=
    (Category.id_comp _).trans (hj.1.trans (hclass.symm.trans hf.1.symm))
  let g := EllObj.Hom.lift j f (𝟙 _) hb
  have hg : g ≫ j = f := EllObj.Hom.lift_comp _ _ _ _
  have hα : α = μ.map g.op β := by
    rw [← hf.2, ← hj.2, ← Functor.map_comp_apply, ← op_comp, hg]
  let g' : weierstrassEllObj W ⟶ weierstrassEllObj V :=
    { base := 𝟙 _
      base_structureMap := Category.id_comp _
      total := g.total
      isPullback := g.isPullback
      zero_total := g.zero_total }
  have hm : absoluteMark W b α =
      (Marking (K := F) (N := N)).map g'.op (absoluteMark V c β) := by
    rw [hα]
    apply (ModuliProblem.gammaEquiv (weierstrassEllObj W)).injective
    apply Subtype.ext
    have H := ModuliProblem.gammaEquiv_map g β
    change (ModuliProblem.gammaEquiv (weierstrassEllObj W)
      ((ModuliProblem.gammaEquiv (weierstrassEllObj W)).symm
        (ModuliProblem.gammaEquiv (modelOver W b) (μ.map g.op β)))).val = _
    rw [Equiv.apply_symm_apply]
    have H' := ModuliProblem.gammaEquiv_map g' (absoluteMark V c β)
    rw [absoluteMark, Equiv.apply_symm_apply] at H'
    exact H.trans H'.symm
  rw [markedFieldWeilValue, markedFieldWeilValue, hm]
  exact fullLevelWeilPairing_map g' rfl N hF (absoluteMark V c β)

omit [NeZero N] [IsSepClosed F] in
include hN in
private theorem fieldLevel_ne_zero (b : Spec (.of F) ⟶ Spec (.of K)) :
    (N : F) ≠ 0 := by
  simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage b).hom).mpr hN

/-- A constant root viewed in a field through the structural map of its
marked Weierstrass presentation. -/
def markedFieldWeilRoot (b : Spec (.of F) ⟶ Spec (.of K)) (ζ : Additive (rootsOfUnity N K)) :
    Additive (rootsOfUnity N F) :=
  Additive.ofMul (restrictRootsOfUnity (Spec.preimage b).hom N ζ.toMul)

end FieldPresentation

section Global

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (h4 : 4 ≤ N)

private abbrev fineLevel := (by decide : 3 ≤ 4).trans h4
private abbrev yOne := NajmanSupersingular.YOneModel.geometricCurve N K

/-- The prescribed label on the actual geometric generic forgetful fibre.
The frames in this definition are used only to compute the field-level
pairing. -/
def HasGenericPairingLabel (x : X (K := K) (N := N)) (ζ : Additive (rootsOfUnity N K)) : Prop :=
  letI : IsIntegral (yOne (K := K) (N := N)) :=
    IgusaTameConnected.yOne_integral K p N h4 ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
  let y := genericPoint (yOne (K := K) (N := N))
  let L := AlgebraicClosure (firstMarkResidue y)
  ∃ (W : WeierstrassCurve (firstMarkResidue y)) (_ : W.IsElliptic)
    (α : affineMarkingType (L := L) (N := N) W (firstMarkResidueBase y))
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 =
      extBase (F := firstMarkResidue y) (L := L) ≫ (yOne (K := K) (N := N)).fromSpecResidueField y),
    ∀ a : geometricFirstFibre hN h4 y,
      geometricFibreValue hN h4 y W α hα a = geometricRoot y ζ ↔
        ConnectedComponents.mk (a.val (closedPoint L)) = ConnectedComponents.mk x

/-- The local specialization input needed at closed points. It asserts the
forward specialization along the good-reduction families on one component
whose geometric generic marking has the prescribed value. -/
def HasClosedPairingSpecialization (x : X (K := K) (N := N))
    (ζ : Additive (rootsOfUnity N K)) : Prop :=
  ∀ (W : WeierstrassCurve K) [W.IsElliptic]
    (α : (Marking (K := K) (N := N)).obj (op (weierstrassEllObj W))),
    (classifyFullLevel α) (closedPoint K) ∈ connectedComponent x →
      fullLevelWeilPairing W N hN α = ζ

/-- The precise good-reduction comparison needed from the field-level Weil
pairing. The two markings are the same full marking on one elliptic
Weierstrass equation, changed to a geometric generic field and to a
ground-field-valued closed point of its DVR. -/
def HasGoodReductionWeilSpecialization (ζ : Additive (rootsOfUnity N K)) : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (F : Type) [Field F] [IsSepClosed F]
    (b : Spec (.of A) ⟶ Spec (.of K))
    (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (Marking (K := K) (N := N)).obj (op (modelOver W b)))
    (j : A →+* F) (s : A →+* K),
    Function.Injective j → IsLocalHom s →
    let bG := Spec.map (CommRingCat.ofHom j) ≫ b
    let bS := Spec.map (CommRingCat.ofHom s) ≫ b
    markedFieldWeilValue (W.map j) bG (fieldLevel_ne_zero hN bG)
      (localMarkBaseChange W b α j) = markedFieldWeilRoot bG ζ →
    markedFieldWeilValue (W.map s) bS (fieldLevel_ne_zero hN bS)
      (localMarkBaseChange W b α s) = markedFieldWeilRoot bS ζ

private def pointInComponent {F : Type} [Field F] (x : X (K := K) (N := N))
    (a : Spec (.of F) ⟶ X (K := K) (N := N))
    (ha : a (closedPoint F) ∈ connectedComponent x) :
    Spec (.of F) ⟶ Comp hN h3 x :=
  IsOpenImmersion.lift (Cι hN h3 x) a (by
    rintro z ⟨u, rfl⟩
    rw [Subsingleton.elim u (closedPoint F)]
    exact ⟨⟨a (closedPoint F), ha⟩, rfl⟩)

omit [IsAlgClosed K] in
@[reassoc]
private theorem pointInComponent_fac {F : Type} [Field F] (x : X (K := K) (N := N))
    (a : Spec (.of F) ⟶ X (K := K) (N := N))
    (ha : a (closedPoint F) ∈ connectedComponent x) :
    pointInComponent hN h3 x a ha ≫ Cι hN h3 x = a :=
  IsOpenImmersion.lift_fac _ _ _

omit [IsAlgClosed K] in
private theorem markedFieldWeilRoot_geometricRoot (y : yOne (K := K) (N := N))
    (ζ : Additive (rootsOfUnity N K)) :
    markedFieldWeilRoot (extBase (F := firstMarkResidue y) (L := AlgebraicClosure (firstMarkResidue y))
      ≫ firstMarkResidueBase y) ζ = geometricRoot y ζ := by
  rw [markedFieldWeilRoot, Spec.preimage_comp, extBase, Spec.preimage_map]
  rfl

include p h4 in
/-- The good-reduction comparison for a DVR suffices to specialize the
prescribed component's actual geometric generic pairing to every closed
ground-field-valued marking of that component. -/
theorem closedPairingSpecialization_of_goodReduction
    (x : X (K := K) (N := N)) (ζ : Additive (rootsOfUnity N K))
    (hlabel : HasGenericPairingLabel (p := p) hN h4 x ζ)
    (hlaw : HasGoodReductionWeilSpecialization hN ζ) :
    HasClosedPairingSpecialization hN x ζ := by
  intro V hV β hβin
  let : V.IsElliptic := hV
  let fine := fineLevel h4
  let C := Comp hN fine x
  let i := Cι hN fine x
  let m := baseMap hN fine
  let aS := classifyFullLevel β
  let bS := pointInComponent hN fine x aS hβin
  have hbS : bS ≫ i = aS := pointInComponent_fac hN fine x aS hβin
  let z := bS (closedPoint K)
  have hc : IsClosed ({z} : Set C) := by
    apply isClosed_singleton_of_section (f := i ≫ m)
    rw [← Category.assoc, hbS]
    exact classifyFullLevel_comp_structure hN fine β
  let A := C.presheaf.stalk z
  let : IsDiscreteValuationRing A := component_stalk_isDVR hN fine x z hc
  let bLocal := C.fromSpecStalk z ≫ i
  obtain ⟨W, hW, α, hα⟩ := exists_equation_at_local_fullLevel hN fine (A := A) bLocal
  let : W.IsElliptic := hW
  let k := bLocal ≫ m
  let s : A →+* K := (Scheme.stalkClosedPointTo bS).hom
  have hs : IsLocalHom s := inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo bS).hom)
  have hsc : Spec.map (CommRingCat.ofHom s) ≫ bLocal = aS := by
    rw [← Category.assoc, CommRingCat.ofHom_hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hbS]
  let : IsIntegral (yOne (K := K) (N := N)) := IgusaTameConnected.yOne_integral K p N h4
    ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
  let y := genericPoint (yOne (K := K) (N := N))
  let L := AlgebraicClosure (firstMarkResidue y)
  obtain ⟨W₁, hW₁, _, α₁, hα₁, _, hα₁in⟩ :=
    exists_weierstrassMark_on_component hN h4 y x
  let : W₁.IsElliptic := hW₁
  let aG : geometricFirstFibre hN h4 y := ⟨classifyFullLevel α₁, hα₁⟩
  let bG := pointInComponent hN fine x aG.val hα₁in
  have hbG : bG ≫ i = aG.val := pointInComponent_fac hN fine x aG.val hα₁in
  let w := bG (closedPoint L)
  let f := forgetOne K N hN h4
  have hwy : f (i w) = y := by
    have H₁ := congrArg (fun a : Spec (.of L) ⟶ X (K := K) (N := N) ↦ a (closedPoint L)) hbG
    have H₂ := congrArg (fun a : Spec (.of L) ⟶ yOne (K := K) (N := N) ↦ a (closedPoint L)) hα₁
    change i w = aG.val (closedPoint L) at H₁
    rw [H₁]
    change f (aG.val (closedPoint L)) = _ at H₂
    exact H₂.trans ((yOne (K := K) (N := N)).fromSpecResidueField_apply y _)
  have hη : w = genericPoint C := by
    have hηy : f (i (genericPoint C)) = y := by
      have hh := (genericPoint_specializes w).map (i ≫ f).continuous
      change f (i (genericPoint C)) ⤳ f (i w) at hh
      rw [hwy] at hh
      exact (hh.antisymm (genericPoint_specializes _)).eq
    have hsame : ConnectedComponents.mk (i w) = ConnectedComponents.mk (i (genericPoint C)) :=
      (ConnectedComponents.coe_eq_coe'.mpr w.property).trans
        (ConnectedComponents.coe_eq_coe'.mpr (genericPoint C).property).symm
    exact i.injective (eq_of_generic_component hN h4 hwy hηy hsame)
  have hwz : w ⤳ z := hη ▸ genericPoint_specializes z
  let d := C.presheaf.stalkSpecializes hwz
  let j₀ := Scheme.stalkClosedPointTo bG
  let j : A →+* L := (d ≫ j₀).hom
  have hj : Function.Injective j := by
    have hF : IsField (C.presheaf.stalk w) := by
      rw [hη]
      exact Field.toIsField C.functionField
    let : Field (C.presheaf.stalk w) := hF.toField
    exact (RingHom.injective j₀.hom).comp (C.stalkSpecializes_injective hwz)
  have hjc : Spec.map (CommRingCat.ofHom j) ≫ bLocal = aG.val := by
    rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, ← Category.assoc
      (Spec.map d), C.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc, hbG]
  obtain ⟨V₀, hV₀, β₀, hβ₀, hlabel'⟩ := hlabel
  let : V₀.IsElliptic := hV₀
  let γ := (geometricFirstFibreEquiv hN h4 y V₀ β₀ hβ₀).symm aG
  have hγ : classifyFullLevel γ.val = aG.val :=
    congrArg Subtype.val ((geometricFirstFibreEquiv hN h4 y V₀ β₀ hβ₀).apply_symm_apply aG)
  let k₀ := extBase (F := firstMarkResidue y) (L := L) ≫ firstMarkResidueBase y
  have hval : markedFieldWeilValue (V₀.baseChange L) k₀ (fieldLevel_ne_zero hN k₀) γ.val =
      markedFieldWeilRoot k₀ ζ := by
    rw [markedFieldWeilRoot_geometricRoot]
    exact (hlabel' aG).mpr (ConnectedComponents.coe_eq_coe'.mpr hα₁in)
  let : (W.map j).IsElliptic := WeierstrassCurve.instIsEllipticMap W j
  let : (W.map s).IsElliptic := WeierstrassCurve.instIsEllipticMap W s
  let kg := Spec.map (CommRingCat.ofHom j) ≫ k
  let ks := Spec.map (CommRingCat.ofHom s) ≫ k
  let αg := localMarkBaseChange W k α j
  let αs := localMarkBaseChange W k α s
  have hαg : classifyFullLevel αg = classifyFullLevel γ.val := by
    rw [classify_localMarkBaseChange, hα, hjc, hγ]
  have hαs : classifyFullLevel αs = aS := by
    rw [classify_localMarkBaseChange, hα, hsc]
  have hbaseG : kg = k₀ :=
    (classifyFullLevel_comp_structure hN fine αg).symm.trans
      ((congrArg (· ≫ m) hαg).trans (classifyFullLevel_comp_structure hN fine γ.val))
  have hsval := hlaw A L k W α j s hj hs
    ((markedFieldWeilValue_eq_of_classify_eq hN fine kg k₀ (fieldLevel_ne_zero hN kg)
      αg γ.val hαg).trans (hval.trans (congrArg (markedFieldWeilRoot · ζ) hbaseG.symm)))
  have hbaseS : ks = 𝟙 _ :=
    (classifyFullLevel_comp_structure hN fine αs).symm.trans
      ((congrArg (· ≫ m) hαs).trans (classifyFullLevel_comp_structure hN fine β))
  have hr : markedFieldWeilRoot ks ζ = ζ := by
    rw [hbaseS, markedFieldWeilRoot, Spec.preimage_id]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rw [toMul_ofMul, restrictRootsOfUnity_coe_apply]
    rfl
  have hβ : markedFieldWeilValue V (𝟙 _) hN β = fullLevelWeilPairing V N hN β := by
    congr 1
  exact hβ.symm.trans ((markedFieldWeilValue_eq_of_classify_eq hN fine ks (𝟙 _)
    (fieldLevel_ne_zero hN ks) αs β hαs).symm.trans (hsval.trans hr))

include p h4 in
/-- Specializing the prescribed generic value on one component suffices to
identify every closed marking with that pairing. The reverse implication uses
the determinant action on the actual full-level components. -/
theorem pairing_eq_iff_component_of_closedSpecialization
    (x : X (K := K) (N := N)) (ζ : Additive (rootsOfUnity N K))
    (hlocal : HasClosedPairingSpecialization hN x ζ)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (α : (Marking (K := K) (N := N)).obj (op (weierstrassEllObj W))) :
    fullLevelWeilPairing W N hN α = ζ ↔
      (classifyFullLevel α) (closedPoint K) ∈ connectedComponent x := by
  refine ⟨fun hζ ↦ ?_, hlocal W α⟩
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  obtain ⟨d, hd⟩ := diagonal_moves_into hN (fineLevel h4) hc
    ((classifyFullLevel α) (closedPoint K)) x
  let β := changeMark (secondDiagonal N d) α
  have hb : (classifyFullLevel β) (closedPoint K) ∈ connectedComponent x := by
    change (classifyFullLevel (changeMark (secondDiagonal N d) α)) (closedPoint K) ∈ _
    rw [classify_changeMark hN (fineLevel h4), Scheme.Hom.comp_apply]
    exact hd
  have hp := hζ.trans (hlocal W β hb).symm
  have H := (fullLevelWeilPairing_eq_iff_component_same_curve (p := p) hN h4 W α β).mp hp
  exact ConnectedComponents.coe_eq_coe'.mp
    (H.trans (ConnectedComponents.coe_eq_coe'.mpr hb))

include p in
/-- If the closed specialization holds on the component labelled by a primitive
root on the geometric generic fibre, that same component cuts out the
prescribed pairing on all closed full-level markings. -/
theorem exists_prescribed_global_component_of_closedSpecialization
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hlocal : ∀ x : X (K := K) (N := N), HasGenericPairingLabel (p := p) hN h4 x ζ →
      HasClosedPairingSpecialization hN x ζ) :
    ∃ x : X (K := K) (N := N), HasGenericPairingLabel (p := p) hN h4 x ζ ∧
      ∀ (W : WeierstrassCurve K) [W.IsElliptic]
        (α : (Marking (K := K) (N := N)).obj (op (weierstrassEllObj W))),
        fullLevelWeilPairing W N hN α = ζ ↔
          (classifyFullLevel α) (closedPoint K) ∈ connectedComponent x := by
  obtain ⟨W, hW, α, hα, C, hC, _⟩ :=
    exists_generic_prescribed_fibre (p := p) hN h4 ζ hζ
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  have hlabel : HasGenericPairingLabel (p := p) hN h4 x ζ :=
    ⟨W, hW, α, hα, hC⟩
  exact ⟨x, hlabel,
    pairing_eq_iff_component_of_closedSpecialization (p := p) hN h4 x ζ (hlocal x hlabel)⟩

include p in
/-- The local good-reduction comparison is enough to identify the prescribed
pairing globally on the geometric generic fibre and all closed full-level
markings, with one and the same connected component. -/
theorem exists_prescribed_global_component_of_goodReduction
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hlaw : HasGoodReductionWeilSpecialization hN ζ) :
    ∃ x : X (K := K) (N := N), HasGenericPairingLabel (p := p) hN h4 x ζ ∧
      ∀ (W : WeierstrassCurve K) [W.IsElliptic]
        (α : (Marking (K := K) (N := N)).obj (op (weierstrassEllObj W))),
        fullLevelWeilPairing W N hN α = ζ ↔
          (classifyFullLevel α) (closedPoint K) ∈ connectedComponent x :=
  exists_prescribed_global_component_of_closedSpecialization (p := p) hN h4 ζ hζ
    (fun x hx ↦ closedPairingSpecialization_of_goodReduction (p := p) hN h4 x ζ hx hlaw)

include p h4 in
/-- The closed specialization hypothesis gives exactly the point containment
needed for the supersingular mass estimate of this marked component. -/
theorem containsPairingPoints_of_closedSpecialization (T : Mark K p N)
    (ζ : Additive (rootsOfUnity N K)) (hlocal : HasClosedPairingSpecialization T.tame T.point ζ) :
    T.ContainsPairingPoints ζ := by
  intro a
  obtain ⟨s, β, hb⟩ := a.property
  have H := (pairing_eq_iff_component_of_closedSpecialization (p := p) T.tame h4 T.point ζ
    hlocal s.equation β.val).mp β.property
  rw [← SetLike.mem_coe, componentOpen_coe, ← hb]
  exact H

include p h4 in
/-- The DVR comparison alone gives the prescribed supersingular containment
for any marked component through a point with the prescribed pairing. -/
theorem containsPairingPoints_of_goodReduction (T : Mark K p N)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hmark : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ)
    (hlaw : HasGoodReductionWeilSpecialization T.tame ζ) :
    T.ContainsPairingPoints ζ := by
  obtain ⟨x, _, hx⟩ :=
    exists_prescribed_global_component_of_goodReduction (p := p) T.tame h4 ζ hζ hlaw
  have ht := (hx T.model.equation T.marking).mp hmark
  change T.point ∈ connectedComponent x at ht
  apply containsPairingPoints_of_closedSpecialization (p := p) h4 T ζ
  intro W hW α ha
  have hg := connectedComponent_eq ht
  exact (hx W α).mpr (hg ▸ ha)

end Global

#print axioms exists_equation_at_local_fullLevel
#print axioms component_stalk_isDVR
#print axioms exists_component_stalk_markings
#print axioms markedFieldWeilValue_eq_of_classify_eq
#print axioms closedPairingSpecialization_of_goodReduction
#print axioms pairing_eq_iff_component_of_closedSpecialization
#print axioms exists_prescribed_global_component_of_closedSpecialization
#print axioms containsPairingPoints_of_closedSpecialization
#print axioms exists_prescribed_global_component_of_goodReduction
#print axioms containsPairingPoints_of_goodReduction

end
end IgusaPrescribedPairing
