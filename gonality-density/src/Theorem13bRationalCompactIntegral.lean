import Theorem13bRationalCompact
import ModularCanonicalGenericIntegral
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding

/-! # The integral projective rational modular curve -/
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open TheoremTwelve.ArithmeticFull IgusaTameCuspInertia IgusaTameComponents
open IgusaTameAction Theorem12FullLevel IgusaFullLevelUniversal
open NajmanSupersingular.YOneModel
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N : ℕ) [NeZero N] (G : Subgroup (GL (Fin 2) (ZMod N))) (hl : 4 ≤ N)
  (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
private theorem hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
local notation "q" => coarseProjection (hn N) (h3 N hl) G
local notation "σ" => fullAction (hn N) (h3 N hl) G
local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

include hd in
/-- The determinant condition makes the rational quotient irreducible. -/
theorem rationalCoarseOpen_irreducible : IrreducibleSpace (rationalCoarseOpen N G hl) := by
  let L := AlgebraicClosure ℚ
  let t := Spec.algebraMap ℚ L
  have hnL : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ L)]
    exact (map_ne_zero (algebraMap ℚ L)).mpr (hn N)
  have : NeZero (N : L) := ⟨hnL⟩
  let hB (x : Spec (.of ℚ)) : (N : (Spec (.of ℚ)).residueField x) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff x).mpr (hn N)
  let a := fieldProjection N hB (𝟙 (Spec (.of ℚ))) (hn N) (h3 N hl)
  let b := fieldProjection N hB t hnL (h3 N hl)
  have : IsIso a := inferInstanceAs (IsIso
    ((fieldIso N hB (𝟙 (Spec (.of ℚ))) (hn N) (h3 N hl)).inv ≫ pullback.fst _ _))
  have : Surjective t := by
    constructor
    intro x
    exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩
  have : Surjective b := inferInstanceAs (Surjective
    ((fieldIso N hB t hnL (h3 N hl)).inv ≫ pullback.fst _ _))
  have : Surjective q := InvariantQuotient.instSurjectiveProjection
    (show InvariantQuotient.HasInvariantAffineCover σ from InvariantQuotient.hasInvariantAffineCover_of_isAffine)
  let j := b ≫ inv a ≫ q
  have : Surjective j := inferInstanceAs (Surjective (b ≫ inv a ≫ q))
  have hj (g : G) : (schemeIso hnL (h3 N hl) g.val).hom ≫ j = j := by
    let m : Gᵐᵒᵖ := MulOpposite.op g
    let s := ((arithmeticAction N hB (h3 N hl) G) m).asIso.hom
    let k := (schemeIso (hn N) (h3 N hl) g.val).hom
    have H₁ : k ≫ a = a ≫ s := fieldProjection_action hB _ (hn N) (h3 N hl) G m
    have H₂ : (schemeIso hnL (h3 N hl) g.val).hom ≫ b = b ≫ s :=
      fieldProjection_action hB t hnL (h3 N hl) G m
    have H₃ : s ≫ inv a = inv a ≫ k := by
      apply (cancel_mono a).mp
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, H₁,
        IsIso.inv_hom_id_assoc]
    have H₄ : k ≫ q = q := changeMark_projection (hn N) (h3 N hl) G g
    calc
      _ = ((schemeIso hnL (h3 N hl) g.val).hom ≫ b) ≫ inv a ≫ q := by
        exact (Category.assoc _ _ _).symm
      _ = b ≫ s ≫ inv a ≫ q := by rw [H₂, Category.assoc]
      _ = b ≫ inv a ≫ k ≫ q := by
        apply congrArg (b ≫ ·)
        exact (Category.assoc s (inv a) q).symm.trans
          ((congrArg (· ≫ q) H₃).trans (Category.assoc (inv a) k q))
      _ = j := by rw [H₄]
  have h₁ : GeometricallyIntegral (structureMap N ℚ) := geometricCurve_rat_geometricallyIntegral N hl
  have : GeometricallyIntegral (structureMap N L) :=
    MorphismProperty.of_isPullback (isPullback_levelProjection N t) h₁
  have : IsIntegral (geometricCurve N L) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap N L)
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  let x := cuspMarkPoint L N hw.toRootsOfUnity (by rwa [hw.val_toRootsOfUnity_coe]) hnL
  let i := componentInclusion L N hnL (h3 N hl) x
  have : IsIntegral (component L N hnL (h3 N hl) x) := component_integral L N hnL (h3 N hl) x
  have : Surjective (i ≫ j) := component_surjects hnL hl G hd j hj x
  exact (i ≫ j).surjective.irreducibleSpace (i ≫ j).continuous

include hd in
/-- The prime-independent proper rational model is integral. -/
theorem rationalXG_integral : IsIntegral (rationalXG N G hl) := by
  have : IrreducibleSpace (rationalCoarseOpen N G hl) := rationalCoarseOpen_irreducible N G hl hd
  have : IrreducibleSpace (rationalXG N G hl) :=
    (rationalXGOpen N G hl).irreducibleSpace_of_isDominant
  have : IsNormalScheme (rationalXG N G hl) := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance rationalXG_over : (rationalXG N G hl).Over (Spec (.of ℚ)) :=
  ⟨rationalXGStructure N G hl⟩

private instance rationalXG_locallyNoetherian : IsLocallyNoetherian (rationalXG N G hl) :=
  LocallyOfFiniteType.isLocallyNoetherian (rationalXGStructure N G hl)

include hd in
/-- A determinant-surjective rational modular curve has a smooth projective model. -/
theorem rationalXG_projective : (rationalXG N G hl).IsProjectiveOver ℚ := by
  have : IsRegular (rationalXG N G hl) := .of_isNormalScheme_of_topologicalKrullDim_le_one
    (rationalXG_dimension N G hl).le
  have : (rationalXG N G hl).IsCurveOver ℚ :=
    Scheme.isCurveOver_iff.mpr ⟨rationalXG_integral N G hl hd,
      rationalXG_isProper N G hl, rationalXG_dimension N G hl⟩
  infer_instance

private instance rationalCoarseOpen_over : (rationalCoarseOpen N G hl).Over (Spec (.of ℚ)) :=
  ⟨rationalCoarseStructure N G hl⟩

private instance rationalCoarseOpen_integral [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)] : IsIntegral (rationalCoarseOpen N G hl) := by
  have := rationalCoarseOpen_irreducible N G hl (Fact.out : G.map Matrix.GeneralLinearGroup.det = ⊤)
  have := rationalCoarseOpen_reduced N G hl
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private instance rationalXG_isRegular : IsRegular (rationalXG N G hl) :=
  .of_isNormalScheme_of_topologicalKrullDim_le_one (rationalXG_dimension N G hl).le

private instance rationalXG_isCurveOver [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)] : (rationalXG N G hl).IsCurveOver ℚ :=
  Scheme.isCurveOver_iff.mpr ⟨rationalXG_integral N G hl (Fact.out : G.map Matrix.GeneralLinearGroup.det = ⊤),
    rationalXG_isProper N G hl, rationalXG_dimension N G hl⟩

private def openFunctionFieldEquiv [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)] {X : Scheme.{0}} [X.Over (Spec (.of ℚ))] [IsIntegral X]
    (j : rationalCoarseOpen N G hl ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalCoarseStructure N G hl) :
    X.functionField ≃ₐ[ℚ] (rationalCoarseOpen N G hl).functionField := by
  have : j.IsOver (Spec (.of ℚ)) := ⟨hj⟩
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenEmbedding.isOpenMap
  exact AlgEquiv.ofRingEquiv (f := j.functionFieldEquiv) (j.functionFieldMap_algebraMap ℚ)

/-- The normalized curve is isomorphic to any regular proper integral curve containing the
same rational coarse modular open. The isomorphism is induced by the common function field. -/
def rationalXGIsoOfOpen [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)] {X : Scheme.{0}} [X.Over (Spec (.of ℚ))]
    [X.IsCurveOver ℚ] [IsRegular X] (j : rationalCoarseOpen N G hl ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalCoarseStructure N G hl) : rationalXG N G hl ≅ X :=
  Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk ℚ (rationalXG N G hl))
    (Scheme.IsCurveOver.valuationRing_stalk ℚ X)
    ((openFunctionFieldEquiv N G hl j hj).trans
      (openFunctionFieldEquiv N G hl (rationalXGOpen N G hl) (rationalXGOpen_over N G hl)).symm)

/-- The comparison of normalized models restricts to the prescribed inclusion of the rational coarse
modular open. -/
theorem rationalXGOpen_comp_isoOfOpen [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)] {X : Scheme.{0}} [X.Over (Spec (.of ℚ))]
    [X.IsCurveOver ℚ] [IsRegular X] (j : rationalCoarseOpen N G hl ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalCoarseStructure N G hl) :
    rationalXGOpen N G hl ≫ (rationalXGIsoOfOpen N G hl j hj).hom = j := by
  let i := rationalXGOpen N G hl
  let m := rationalXGIsoOfOpen N G hl j hj
  let a := openFunctionFieldEquiv N G hl i (rationalXGOpen_over N G hl)
  let b := openFunctionFieldEquiv N G hl j hj
  have : i.IsOver (Spec (.of ℚ)) := ⟨rationalXGOpen_over N G hl⟩
  have : j.IsOver (Spec (.of ℚ)) := ⟨hj⟩
  have : m.hom.IsOver (Spec (.of ℚ)) := by
    dsimp [m, rationalXGIsoOfOpen]
    infer_instance
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenEmbedding.isOpenMap
  have hm : m.hom.functionFieldMap = CommRingCat.ofHom (b.trans a.symm).toAlgHom.toRingHom :=
    Scheme.functionFieldMap_homOfFunctionFieldAlgHom _ _
  change i ≫ m.hom = j
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of ℚ))
  rw [Scheme.Hom.functionFieldMap_comp, hm]
  exact CommRingCat.hom_ext (RingHom.ext fun z ↦ a.apply_symm_apply (b z))

/-- There is a unique isomorphism over ℚ extending the given identification of the coarse open. -/
theorem rationalXG_existsUnique_isoOfOpen [Fact (G.map Matrix.GeneralLinearGroup.det = ⊤)]
    {X : Scheme.{0}} [X.Over (Spec (.of ℚ))] [X.IsCurveOver ℚ] [IsRegular X]
    (j : rationalCoarseOpen N G hl ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of ℚ)) = rationalCoarseStructure N G hl) :
    ∃! e : rationalXG N G hl ≅ X, e.hom.IsOver (Spec (.of ℚ)) ∧
      rationalXGOpen N G hl ≫ e.hom = j := by
  let e := rationalXGIsoOfOpen N G hl j hj
  have he : e.hom.IsOver (Spec (.of ℚ)) := by
    dsimp [e, rationalXGIsoOfOpen]
    infer_instance
  have hei := rationalXGOpen_comp_isoOfOpen N G hl j hj
  refine ⟨e, ⟨he, hei⟩, ?_⟩
  rintro a ⟨ha, hai⟩
  let i := rationalXGOpen N G hl
  have : i.IsOver (Spec (.of ℚ)) := ⟨rationalXGOpen_over N G hl⟩
  apply Iso.ext
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of ℚ))
  apply (cancel_mono i.functionFieldMap).mp
  rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
  have congr (u v : rationalCoarseOpen N G hl ⟶ X) [IsDominant u] [IsDominant v]
      (h : u = v) : u.functionFieldMap = v.functionFieldMap := by
    subst v
    rfl
  exact congr _ _ (hai.trans hei.symm)

#print axioms rationalXG_existsUnique_isoOfOpen
#print axioms rationalXGOpen_comp_isoOfOpen
#print axioms rationalXG_integral
#print axioms rationalXG_projective
end
end Theorem13
