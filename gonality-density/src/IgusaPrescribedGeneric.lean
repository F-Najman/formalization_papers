import IgusaAllTameExactMass

/-! # The prescribed Weil pairing on geometric first-marked fibres -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open WeierstrassCurve IgusaPrincipalMass IgusaTameAction IgusaFullLevelUniversal
open IgusaTameCuspInertia IgusaTameForgetOne IgusaGenericOrientation
open IgusaTameComponents IgusaGenericComponent
open scoped MatrixGroups

namespace IgusaPrescribedPairing

noncomputable section

attribute [local instance] Classical.decEq

variable {K : Type} [Field K] {N p : ℕ} [NeZero N]
  (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)


private abbrev FirstScheme (K : Type) [Field K] (N : ℕ) [NeZero N] :=
  NajmanSupersingular.YOneModel.geometricCurve N K

private abbrev Geo {K : Type} [Field K] {N : ℕ} [NeZero N] (y : FirstScheme K N) :=
  AlgebraicClosure (firstMarkResidue y)

private abbrev MarkAt {K : Type} [Field K] {N : ℕ} [NeZero N] (y : FirstScheme K N)
    (W : WeierstrassCurve (firstMarkResidue y)) [W.IsElliptic] :=
  affineMarkingType (L := Geo y) (N := N) W (firstMarkResidueBase y)

private abbrev h3 := (by decide : 3 ≤ 4).trans h4

variable (y : (FirstScheme K N))

variable (W : WeierstrassCurve (firstMarkResidue y)) [W.IsElliptic]

private abbrev baseEmbedding : K →+* Geo y :=
  (algebraMap (firstMarkResidue y) (Geo y)).comp (Spec.preimage (firstMarkResidueBase y)).hom

include hN in
private theorem level_ne_zero : (N : (Geo y)) ≠ 0 := by
  simpa only [map_natCast] using (_root_.map_ne_zero (baseEmbedding y)).mpr hN

/-- The actual Weil pairing of the full marking on the curve over the geometric
residue field. -/
def geometricValue (α : (MarkAt y W)) : Additive (rootsOfUnity N (Geo y)) :=
  fullLevelWeilPairing (W.baseChange (Geo y)) N (level_ne_zero hN y) (coordinateMark W (firstMarkResidueBase y) α)

/-- The given root of unity, viewed over the geometric residue field. -/
def geometricRoot (ζ : Additive (rootsOfUnity N K)) : Additive (rootsOfUnity N (Geo y)) :=
  Additive.ofMul (restrictRootsOfUnity (baseEmbedding y) N ζ.toMul)

private theorem geometricRoot_primitive (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    IsPrimitiveRoot ((geometricRoot y ζ).toMul : (Geo y)ˣ) N := by
  apply IsPrimitiveRoot.coe_units_iff.mp
  rw [geometricRoot, toMul_ofMul, restrictRootsOfUnity_coe_apply]
  exact (IsPrimitiveRoot.coe_units_iff.mpr hζ).map_of_injective (baseEmbedding y).injective

private abbrev genericBase : Spec (.of (Geo y)) ⟶ (FirstScheme K N) :=
  extBase (F := firstMarkResidue y) (L := Geo y) ≫
    (FirstScheme K N).fromSpecResidueField y

private abbrev center (α : (MarkAt y W)) : (fullLevelScheme K N) := classifyFullLevel α (closedPoint (Geo y))

private theorem center_over_point {α : (MarkAt y W)}
    (h : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y) :
    forgetOne K N hN h4 (center y W α) = y :=
  (congrArg (fun m : Spec (.of (Geo y)) ⟶ (FirstScheme K N) => m (closedPoint (Geo y))) h).trans
    ((FirstScheme K N).fromSpecResidueField_apply y _)

private theorem diagonal_same_first (β : (gammaOneNaive (Spec (.of K)) N).obj (op (fieldModel W (firstMarkResidueBase y)))) (α : (MarkAt y W))
    (hα : firstMark hN α = (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β)
    (d : (ZMod N)ˣ) :
    firstMark hN (changeMark (secondDiagonal N d) α) =
      (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β :=
  (firstMark_secondDiagonal hN α d).trans hα

private theorem diagonal_over_point (α : (MarkAt y W))
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y) (d : (ZMod N)ˣ) :
    classifyFullLevel (changeMark (secondDiagonal N d) α) ≫
      forgetOne K N hN h4 = genericBase y :=
  (forget_diagonal hN h4 α d).trans hα

private theorem diagonal_center (α : (MarkAt y W)) (d : (ZMod N)ˣ) :
    center y W (changeMark (secondDiagonal N d) α) =
      (diagIso hN (h3 h4) d).hom (center y W α) :=
  congrArg (fun m : Spec (.of (Geo y)) ⟶ (fullLevelScheme K N) => m (closedPoint (Geo y)))
    (classify_changeMark hN (h3 h4) (secondDiagonal N d) α)

private theorem geometricValue_diagonal (α : (MarkAt y W)) (d : (ZMod N)ˣ) :
    geometricValue hN y W (changeMark (secondDiagonal N d) α) =
      (d : ZMod N) • geometricValue hN y W α := by
  rw [geometricValue, coordinateMark_changeMark, pairing_changeMark, det_secondDiagonal]
  rfl

private theorem scaledValue_injective (α : (MarkAt y W)) :
    Function.Injective (fun c : ZMod N => c • geometricValue hN y W α) := by
  let V := W.baseChange (Geo y)
  let hL := level_ne_zero hN y
  let a := fullLevelEquivBasis V N hL (coordinateMark W (firstMarkResidueBase y) α)
  intro c d h
  apply sub_eq_zero.mp
  apply (Isogeny.isAlt_weilPairingBilin V N hL).eq_zero_of_smul_apply_basis_eq_zero a
    (Isogeny.separatingLeft_weilPairingBilin V N hL)
  change (c - d) • geometricValue hN y W α = 0
  rwa [sub_smul, sub_eq_zero]

variable [IsAlgClosed K]

/-- On the geometric generic fibre, two full markings with the same first mark
defined over the residue field have equal Weil pairing if their classifying
points lie on the same connected component. -/
theorem geometricValue_eq_of_generic_component [IrreducibleSpace (FirstScheme K N)]
    (hy : y = genericPoint (FirstScheme K N)) (β : (gammaOneNaive (Spec (.of K)) N).obj (op (fieldModel W (firstMarkResidueBase y)))) {α α' : (MarkAt y W)}
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
    (hα' : classifyFullLevel α' ≫ forgetOne K N hN h4 = genericBase y)
    (hfirst : firstMark hN α = (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β)
    (hfirst' : firstMark hN α' = (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β)
    (hc : ConnectedComponents.mk (center y W α) = ConnectedComponents.mk (center y W α')) :
    geometricValue hN y W α = geometricValue hN y W α' := by
  have he := eq_of_generic_component hN h4
    ((center_over_point hN h4 y W hα).trans hy)
    ((center_over_point hN h4 y W hα').trans hy) hc
  obtain ⟨σ, hσ⟩ := IgusaGeometricFibre.exists_conjugate (forgetOne K N hN h4) y
    (classifyFullLevel α) (classifyFullLevel α') hα (hα'.trans hα.symm) he
  let k := extensionAut W (firstMarkResidueBase y) σ.toAlgHom
  let αₛ := (gamma (Spec (CommRingCat.of K)) N).map k.op α
  have hc' : classifyFullLevel αₛ = classifyFullLevel α' :=
    (classifyFullLevel_map k α).trans hσ
  have hm : firstMark hN αₛ = firstMark hN α' := by
    dsimp only [αₛ, k]
    rw [firstMark_map, hfirst, hfirst', ← Functor.map_comp_apply, ← op_comp,
      extensionAut_comp_modelProjection]
  have hmark := mark_eq_of_classify_of_firstMark_eq hN h4 hc' hm
  let : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  exact (pairing_eq_of_conjugate W (firstMarkResidueBase y) (level_ne_zero hN y) σ
    (hζ.map_of_injective (Spec.preimage (firstMarkResidueBase y)).hom.injective) hmark).symm

variable [Fact p.Prime] [CharP K p]

include p in
/-- Over the geometric generic fibre, equality of Weil pairings is equivalent
to equality of the connected components of the two classifying points. -/
theorem geometricValue_eq_iff_generic_component [IrreducibleSpace (FirstScheme K N)]
    (hy : y = genericPoint (FirstScheme K N)) (β : (gammaOneNaive (Spec (.of K)) N).obj (op (fieldModel W (firstMarkResidueBase y)))) {α α' : (MarkAt y W)}
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
    (hα' : classifyFullLevel α' ≫ forgetOne K N hN h4 = genericBase y)
    (hfirst : firstMark hN α = (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β)
    (hfirst' : firstMark hN α' = (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := (Geo y)) (firstMarkResidueBase y)).op β) :
    geometricValue hN y W α = geometricValue hN y W α' ↔
      ConnectedComponents.mk (center y W α) = ConnectedComponents.mk (center y W α') := by
  refine ⟨fun h => ?_, geometricValue_eq_of_generic_component hN h4 y W hy β hα hα' hfirst hfirst'⟩
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  obtain ⟨d, hd⟩ := diagonal_moves_into hN (h3 h4) hc (center y W α) (center y W α')
  have hd' : ConnectedComponents.mk (center y W (changeMark (secondDiagonal N d) α)) =
      ConnectedComponents.mk (center y W α') :=
    ConnectedComponents.coe_eq_coe'.mpr (diagonal_center hN h4 y W α d ▸ hd)
  have he := geometricValue_eq_of_generic_component hN h4 y W hy β
    (diagonal_over_point hN h4 y W α hα d) hα' (diagonal_same_first hN y W β α hfirst d) hfirst' hd'
  rw [geometricValue_diagonal, ← h] at he
  have hd1 : d = 1 := Units.ext (scaledValue_injective hN y W α
    (he.trans (one_smul (ZMod N) (geometricValue hN y W α)).symm))
  simpa only [hd1, map_one, changeMark_one] using hd'

omit [IsAlgClosed K] in
private theorem geometricValue_twist (α : MarkAt y W)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃ d : (ZMod N)ˣ, geometricValue hN y W (changeMark (secondDiagonal N d) α) =
      geometricRoot y ζ := by
  let V := W.baseChange (Geo y)
  let hL := level_ne_zero hN y
  let e := fullLevelEquivBasis V N hL
  let α' := coordinateMark W (firstMarkResidueBase y) α
  obtain ⟨B⟩ := nonempty_weilBases V N hL (geometricRoot y ζ)
    (geometricRoot_primitive y ζ hζ)
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e α')).surjective B.val
  have hm : e (changeMark g α') = B.val :=
    (basis_changeMark V hL g α').trans hg
  refine ⟨Matrix.GeneralLinearGroup.det g, ?_⟩
  rw [geometricValue_diagonal]
  change ((Matrix.GeneralLinearGroup.det g : (ZMod N)ˣ) : ZMod N) •
    fullLevelWeilPairing V N hL α' = _
  rw [← pairing_changeMark V hL g α']
  change Isogeny.weilPairingBilin V N hL (e (changeMark g α') 0)
    (e (changeMark g α') 1) = geometricRoot y ζ
  rw [hm]
  exact B.property

include p in
/-- Each prescribed primitive Weil pairing labels exactly one component via the
geometric generic fibre. The label agrees with the actual pairing on every
full marking on the indicated first-marked Weierstrass equation in that fibre. -/
theorem existsUnique_component_of_prescribed_genericValue
    [IrreducibleSpace (FirstScheme K N)] (hy : y = genericPoint (FirstScheme K N))
    (β : (gammaOneNaive (Spec (.of K)) N).obj (op (fieldModel W (firstMarkResidueBase y))))
    (α : MarkAt y W)
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
    (hfirst : firstMark hN α =
      (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := Geo y) (firstMarkResidueBase y)).op β)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃! C : ConnectedComponents (fullLevelScheme K N), ∀ γ : MarkAt y W,
      (classifyFullLevel γ ≫ forgetOne K N hN h4 = genericBase y) →
      (firstMark hN γ =
        (gammaOneNaive (Spec (.of K)) N).map (modelProjection (L := Geo y) (firstMarkResidueBase y)).op β) →
      (geometricValue hN y W γ = geometricRoot y ζ ↔ ConnectedComponents.mk (center y W γ) = C) := by
  obtain ⟨d, hd⟩ := geometricValue_twist hN y W α ζ hζ
  let a := changeMark (secondDiagonal N d) α
  have ha := diagonal_over_point hN h4 y W α hα d
  have hf := diagonal_same_first hN y W β α hfirst d
  refine ⟨ConnectedComponents.mk (center y W a), ?_, fun C hC => ?_⟩
  · intro γ hγ hγ'
    rw [← hd]
    exact geometricValue_eq_iff_generic_component (p := p) hN h4 y W hy β hγ ha hγ' hf
  · exact ((hC a ha hf).mp hd).symm

/-- The actual field-valued maps in the fibre of the forgetful morphism. -/
abbrev geometricFirstFibre :=
  {a : Spec (.of (Geo y)) ⟶ fullLevelScheme K N //
    a ≫ forgetOne K N hN h4 = genericBase y}

/-- In the actual geometric fibre, classifying the markings with a given first mark
gives a bijection. This holds above all points of the first-marked curve. -/
def geometricFirstFibreEquiv (α : MarkAt y W)
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y) :
    {γ : MarkAt y W // firstMark hN γ = firstMark hN α} ≃ geometricFirstFibre hN h4 y :=
  Equiv.ofBijective
    (fun γ => ⟨classifyFullLevel γ.val, by
      rwa [classifyFullLevel_forgetOne, classifyFirstMark, γ.property,
        ← classifyFirstMark, ← classifyFullLevel_forgetOne]⟩)
    ⟨fun γ δ H => Subtype.ext (mark_eq_of_classify_of_firstMark_eq hN h4
      (congrArg Subtype.val H) (γ.property.trans δ.property.symm)), by
      intro a
      obtain ⟨γ, hγ, hfirst⟩ := exists_mark_of_forgetOne_fibre hN h4 α a.val
        (a.property.trans (hα.symm.trans (classifyFullLevel_forgetOne hN h4 α)))
      exact ⟨⟨γ, hfirst⟩, Subtype.ext hγ⟩⟩

/-- The Weil pairing of the unique full marking on the indicated first-marked
equation that represents a geometric point of the forgetful fibre. -/
def geometricFibreValue (α : MarkAt y W)
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
    (a : geometricFirstFibre hN h4 y) : Additive (rootsOfUnity N (Geo y)) :=
  geometricValue hN y W ((geometricFirstFibreEquiv hN h4 y W α hα).symm a).val

include p in
/-- Each primitive Weil pairing cuts out exactly one component on the actual
geometric generic fibre. The first-marked equation and a full marking on it
exist, and each map in the fibre is classified on that same equation. -/
theorem exists_generic_prescribed_fibre
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    let : IsIntegral (FirstScheme K N) := IgusaTameConnected.yOne_integral K p N h4
      ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
    let y := genericPoint (FirstScheme K N)
    ∃ (W : WeierstrassCurve (firstMarkResidue y)) (_ : W.IsElliptic) (α : MarkAt y W)
      (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y),
      ∃! C : ConnectedComponents (fullLevelScheme K N), ∀ a : geometricFirstFibre hN h4 y,
        geometricFibreValue hN h4 y W α hα a = geometricRoot y ζ ↔
          ConnectedComponents.mk (a.val (closedPoint (Geo y))) = C := by
  let : IsIntegral (FirstScheme K N) := IgusaTameConnected.yOne_integral K p N h4
    ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
  let y := genericPoint (FirstScheme K N)
  obtain ⟨x, _⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  obtain ⟨W, hW, β, α, hα, hfirst, _⟩ := exists_weierstrassMark_on_component hN h4 y x
  let : W.IsElliptic := hW
  refine ⟨W, hW, α, hα, ?_⟩
  let e := geometricFirstFibreEquiv hN h4 y W α hα
  set P : ConnectedComponents (fullLevelScheme K N) → Prop := fun C =>
    ∀ a : geometricFirstFibre hN h4 y,
      geometricFibreValue hN h4 y W α hα a = geometricRoot y ζ ↔
        ConnectedComponents.mk (a.val (closedPoint (Geo y))) = C
  have H := existsUnique_component_of_prescribed_genericValue (p := p) hN h4 y W rfl
    β α hα hfirst ζ hζ
  refine (existsUnique_congr ?_).mp H
  intro C
  change _ ↔ P C
  constructor
  · intro h a
    let γ := e.symm a
    have hc : classifyFullLevel γ.val = a.val :=
      congrArg Subtype.val (e.apply_symm_apply a)
    exact (h γ.val ((congrArg (· ≫ forgetOne K N hN h4) hc).trans a.property)
      (γ.property.trans hfirst)).trans (Iff.of_eq (congrArg
        (fun m : Spec (.of (Geo y)) ⟶ fullLevelScheme K N =>
          ConnectedComponents.mk (m (closedPoint (Geo y))) = C) hc))
  · intro h γ hγ hγ'
    let δ : {γ : MarkAt y W // firstMark hN γ = firstMark hN α} :=
      ⟨γ, hγ'.trans hfirst.symm⟩
    have hc := h (e δ)
    change geometricValue hN y W (e.symm (e δ)).val = geometricRoot y ζ ↔
      ConnectedComponents.mk (center y W γ) = C at hc
    rwa [Equiv.symm_apply_apply] at hc

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem component_eq_iff_unique_factor {L : Type} [Field L]
    (a : Spec (.of L) ⟶ fullLevelScheme K N) (x : fullLevelScheme K N) :
    ConnectedComponents.mk (a (closedPoint L)) = ConnectedComponents.mk x ↔
      ∃! f : Spec (.of L) ⟶ component K N hN (h3 h4) x,
        f ≫ componentInclusion K N hN (h3 h4) x = a := by
  let U := componentOpen K N hN (h3 h4) x
  constructor
  · intro hx
    have hr : Set.range a ⊆ Set.range U.ι := by
      rintro z ⟨s, rfl⟩
      rw [Subsingleton.elim s (closedPoint L), Scheme.Opens.range_ι]
      exact ConnectedComponents.coe_eq_coe'.mp hx
    refine ⟨IsOpenImmersion.lift U.ι a hr, IsOpenImmersion.lift_fac U.ι a hr, ?_⟩
    intro g hg
    exact (cancel_mono U.ι).mp (hg.trans (IsOpenImmersion.lift_fac U.ι a hr).symm)
  · rintro ⟨f, hf, _⟩
    apply ConnectedComponents.coe_eq_coe'.mpr
    have he := congrArg (fun m : Spec (.of L) ⟶ fullLevelScheme K N => m (closedPoint L)) hf
    exact he ▸ (f (closedPoint L)).property

include p in
/-- The clopen full-level component selected by a prescribed primitive pairing
represents the prescribed fibre on geometric generic test points. -/
theorem exists_prescribed_generic_component_factorization
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    let : IsIntegral (FirstScheme K N) := IgusaTameConnected.yOne_integral K p N h4
      ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
    let y := genericPoint (FirstScheme K N)
    ∃ (W : WeierstrassCurve (firstMarkResidue y)) (_ : W.IsElliptic) (α : MarkAt y W)
      (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
      (x : fullLevelScheme K N), ∀ a : geometricFirstFibre hN h4 y,
        geometricFibreValue hN h4 y W α hα a = geometricRoot y ζ ↔
          ∃! f : Spec (.of (Geo y)) ⟶ component K N hN (h3 h4) x,
            f ≫ componentInclusion K N hN (h3 h4) x = a.val := by
  obtain ⟨W, hW, α, hα, C, hC, _⟩ :=
    exists_generic_prescribed_fibre (p := p) hN h4 ζ hζ
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  exact ⟨W, hW, α, hα, x, fun a =>
    (hC a).trans (component_eq_iff_unique_factor hN h4 a.val x)⟩

omit [NeZero N] in
private theorem secondDiagonal_action (d : (ZMod N)ˣ) (a b : ZMod N) :
    zmodProdMulAutEquiv N (secondDiagonal N d) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (a, (d : ZMod N) * b) := by
  rw [zmodProdMulAutEquiv_apply]
  change Multiplicative.ofAdd
    (diagGL ![(1 : (ZMod N)ˣ), d] 0 0 * a + diagGL ![(1 : (ZMod N)ˣ), d] 0 1 * b,
      diagGL ![(1 : (ZMod N)ˣ), d] 1 0 * a + diagGL ![(1 : (ZMod N)ˣ), d] 1 1 * b) = _
  simp [diagGL_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

omit [NeZero N] in
private theorem upper_diagonal_mul (r : ZMod N) (d : (ZMod N)ˣ) :
    upperUnipotent r * secondDiagonal N d =
      secondDiagonal N d * upperUnipotent (r * (d : ZMod N)) := by
  apply (zmodProdMulAutEquiv N).injective
  apply MulEquiv.ext
  intro z
  rcases Multiplicative.ofAdd.surjective z with ⟨⟨a, b⟩, rfl⟩
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, secondDiagonal_action,
    upperUnipotent_apply, upperUnipotent_apply, secondDiagonal_action, _root_.mul_assoc]

include p in
/-- Every upper-unipotent change of basis fixes each connected component. -/
theorem upperUnipotent_preserves_component (r : ZMod N) (x : fullLevelScheme K N) :
    ConnectedComponents.mk ((schemeIso hN (h3 h4) (upperUnipotent r)).hom x) =
      ConnectedComponents.mk x := by
  let : NeZero (N : K) := ⟨hN⟩
  let hp := (not_congr (CharP.cast_eq_zero_iff K p N)).mp hN
  let : IsIntegral (FirstScheme K N) := IgusaTameConnected.yOne_integral K p N h4 hp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hζ.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint K N η hη hN
  have hfix (s : ZMod N) : (schemeIso hN (h3 h4) (upperUnipotent s)).hom c = c :=
    cuspMarkPoint_fixed_upper K N η hη hN (h3 h4) s
  obtain ⟨d, hd⟩ := diagonalOrbit_of_unipotent_fixed hN h4 c hfix x
  let q := (diagIso hN (h3 h4) d).hom c
  let u := schemeIso hN (h3 h4) (upperUnipotent r)
  have he : u.hom q = q := by
    let s := r * ((d⁻¹ : (ZMod N)ˣ) : ZMod N)
    have hs : s * (d : ZMod N) = r := by
      dsimp only [s]
      rw [_root_.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, _root_.mul_one]
    have hm := upper_diagonal_mul s d
    rw [hs] at hm
    have H : (diagIso hN (h3 h4) d).hom ≫ u.hom =
        (schemeIso hN (h3 h4) (upperUnipotent s)).hom ≫ (diagIso hN (h3 h4) d).hom := by
      exact (schemeIso_mul hN (h3 h4) _ _).symm.trans
        ((congrArg (fun g => (schemeIso hN (h3 h4) g).hom) hm.symm).trans
          (schemeIso_mul hN (h3 h4) _ _))
    exact (congrArg (fun f : fullLevelScheme K N ⟶ fullLevelScheme K N => f c) H).trans
      (congrArg (diagIso hN (h3 h4) d).hom (hfix s))
  change q ∈ connectedComponent x at hd
  have hx : x ∈ connectedComponent q := by
    rw [← connectedComponent_eq hd]
    exact mem_connectedComponent
  have hu : u.hom x ∈ connectedComponent (u.hom q) :=
    u.hom.homeomorph.image_connectedComponent q ▸ ⟨x, hx, rfl⟩
  rw [he, ← connectedComponent_eq hd] at hu
  exact ConnectedComponents.coe_eq_coe'.mpr hu

include p h4 in
/-- Over any geometric fibre of the forgetful map, the Weil pairing identifies
the connected components among full markings of the same first-marked curve. -/
theorem geometricValue_eq_iff_component_same_firstMark {α α' : MarkAt y W}
    (hfirst : firstMark hN α' = firstMark hN α) :
    geometricValue hN y W α = geometricValue hN y W α' ↔
      ConnectedComponents.mk (center y W α) = ConnectedComponents.mk (center y W α') := by
  obtain ⟨r, d, hm⟩ := IgusaTameFirstVectorOrbit.exists_upperUnipotent_mul_secondDiagonal_changeMark
    hN (level_ne_zero hN y) (extBase ≫ firstMarkResidueBase y)
    (W.baseChange (Geo y)).toEllipticCurveGeom α α' hfirst
  let g := upperUnipotent r * secondDiagonal N d
  have hdet : Matrix.GeneralLinearGroup.det g = d := by
    dsimp only [g]
    rw [map_mul, det_secondDiagonal]
    simp [upperUnipotent]
  have hv : geometricValue hN y W α' = (d : ZMod N) • geometricValue hN y W α := by
    rw [← hm]
    change fullLevelWeilPairing _ _ _ (coordinateMark W (firstMarkResidueBase y) (changeMark g α)) = _
    rw [coordinateMark_changeMark, pairing_changeMark, hdet]
    rfl
  let D := fun v : (ZMod N)ˣ =>
    ConnectedComponents.mk ((diagIso hN (h3 h4) v).hom (center y W α))
  have ht : ConnectedComponents.mk (center y W α') = D d := by
    have H := congrArg (fun m : Spec (.of (Geo y)) ⟶ fullLevelScheme K N =>
        m (closedPoint (Geo y))) (classify_changeMark hN (h3 h4) g α)
    rw [hm, schemeIso_mul] at H
    change center y W α' = (diagIso hN (h3 h4) d).hom
      ((schemeIso hN (h3 h4) (upperUnipotent r)).hom (center y W α)) at H
    rw [H]
    apply ConnectedComponents.coe_eq_coe'.mpr
    have J := ConnectedComponents.coe_eq_coe'.mp
      (upperUnipotent_preserves_component (p := p) hN h4 r (center y W α))
    exact (diagIso hN (h3 h4) d).hom.homeomorph.image_connectedComponent _ ▸ ⟨_, J, rfl⟩
  have ht1 : D 1 = ConnectedComponents.mk (center y W α) := by
    dsimp only [D, diagIso]
    rw [map_one, schemeIso_one]
    rfl
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  have hD : Function.Injective D :=
    (diagonal_componentOrbit_bijective hN (h3 h4) hc
      (IgusaAllTame.card_geometric_components (p := p) hN h4).ge _).1
  constructor
  · intro h
    have hd : d = 1 := Units.ext (scaledValue_injective hN y W α
      ((hv.symm.trans h.symm).trans (one_smul (ZMod N) (geometricValue hN y W α)).symm))
    exact ht1.symm.trans ((congrArg D hd).symm.trans ht.symm)
  · intro h
    have hd : d = 1 := hD (ht.symm.trans (h.symm.trans ht1.symm))
    rw [hv, hd, Units.val_one, one_smul]

include p in
/-- The actual pairing distinguishes components on every geometric first-marked
fibre, including closed fibres. -/
theorem geometricFibreValue_eq_iff_component (α : MarkAt y W)
    (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
    (a a' : geometricFirstFibre hN h4 y) :
    geometricFibreValue hN h4 y W α hα a = geometricFibreValue hN h4 y W α hα a' ↔
      ConnectedComponents.mk (a.val (closedPoint (Geo y))) =
        ConnectedComponents.mk (a'.val (closedPoint (Geo y))) := by
  let e := geometricFirstFibreEquiv hN h4 y W α hα
  let β := e.symm a
  let β' := e.symm a'
  have ha : classifyFullLevel β.val = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have ha' : classifyFullLevel β'.val = a'.val := congrArg Subtype.val (e.apply_symm_apply a')
  have H := geometricValue_eq_iff_component_same_firstMark (p := p) hN h4 y W
    (β'.property.trans β.property.symm)
  change _ ↔ ConnectedComponents.mk (a.val (closedPoint (Geo y))) = _
  refine H.trans ?_
  change ConnectedComponents.mk (classifyFullLevel β.val (closedPoint (Geo y))) =
    ConnectedComponents.mk (classifyFullLevel β'.val (closedPoint (Geo y))) ↔ _
  rw [ha, ha']

include p in
/-- On every individual geometric forgetful fibre a prescribed primitive pairing
labels a unique connected component. The component is specified by its factorization
property on the entire indicated fibre. -/
theorem exists_prescribed_component_on_geometric_fibre
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃ (W : WeierstrassCurve (firstMarkResidue y)) (_ : W.IsElliptic) (α : MarkAt y W)
      (hα : classifyFullLevel α ≫ forgetOne K N hN h4 = genericBase y)
      (x : fullLevelScheme K N), ∀ a : geometricFirstFibre hN h4 y,
        geometricFibreValue hN h4 y W α hα a = geometricRoot y ζ ↔
          ∃! f : Spec (.of (Geo y)) ⟶ component K N hN (h3 h4) x,
            f ≫ componentInclusion K N hN (h3 h4) x = a.val := by
  let : IsIntegral (FirstScheme K N) := IgusaTameConnected.yOne_integral K p N h4
    ((not_congr (CharP.cast_eq_zero_iff K p N)).mp hN)
  obtain ⟨c, _⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  obtain ⟨W, hW, _, α, hα, _, _⟩ := exists_weierstrassMark_on_component hN h4 y c
  let : W.IsElliptic := hW
  obtain ⟨d, hd⟩ := geometricValue_twist hN y W α ζ hζ
  let β := changeMark (secondDiagonal N d) α
  let e := geometricFirstFibreEquiv hN h4 y W α hα
  let b := e ⟨β, firstMark_secondDiagonal hN α d⟩
  have hb : geometricFibreValue hN h4 y W α hα b = geometricRoot y ζ := by
    change geometricValue hN y W (e.symm (e _)).val = _
    rw [Equiv.symm_apply_apply]
    exact hd
  refine ⟨W, hW, α, hα, b.val (closedPoint (Geo y)), fun a => ?_⟩
  rw [← hb]
  exact (geometricFibreValue_eq_iff_component (p := p) hN h4 y W α hα a b).trans
    (component_eq_iff_unique_factor hN h4 a.val (b.val (closedPoint (Geo y))))

#print axioms geometricValue_eq_of_generic_component
#print axioms geometricValue_eq_iff_generic_component
#print axioms existsUnique_component_of_prescribed_genericValue
#print axioms geometricFirstFibreEquiv
#print axioms exists_generic_prescribed_fibre
#print axioms exists_prescribed_generic_component_factorization
#print axioms upperUnipotent_preserves_component
#print axioms geometricValue_eq_iff_component_same_firstMark
#print axioms geometricFibreValue_eq_iff_component
#print axioms exists_prescribed_component_on_geometric_fibre

end
end IgusaPrescribedPairing
