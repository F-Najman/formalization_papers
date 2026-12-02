import IgusaFullLevelUniversalNormalization

/-!
# Morphisms of proper normalizations
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass IgusaPrimitiveChart IsLocalRing

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Generic

variable {A B S Y : Scheme.{u}} [IsIntegral A] [IsIntegral B] [QuasiSeparatedSpace Y]
  (f : A ⟶ S) (g : B ⟶ S) (j : S ⟶ Y)
  (t : A ⟶ B) [IsDominant t] (ht : t ≫ g = f)

omit [QuasiSeparatedSpace Y] in
include ht in
private theorem coverSpecMap_comp :
    Spec.map t.functionFieldMap ≫ coverGenericMap g j = coverGenericMap f j := by
  change Spec.map t.functionFieldMap ≫ (B.fromSpecStalk (genericPoint B) ≫ g) ≫ j =
    (A.fromSpecStalk (genericPoint A) ≫ f) ≫ j
  rw [← Category.assoc (Spec.map t.functionFieldMap) (B.fromSpecStalk (genericPoint B) ≫ g) j,
    ← Category.assoc (Spec.map t.functionFieldMap) (B.fromSpecStalk (genericPoint B)) g,
    Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
  exact congrArg (· ≫ j) ((Category.assoc _ t g).trans (congrArg (_ ≫ ·) ht))

/-- A dominant map of affine covers over the same base induces a map of proper
normalizations. -/
def coverNormalizationMapOf :
    coverNormalization f j ⟶ coverNormalization g j :=
  (coverGenericMap f j).normalizationMap (coverGenericMap g j)
    (Spec.map t.functionFieldMap) (coverSpecMap_comp f g j t ht)

@[reassoc]
theorem coverNormalizationMapOf_comp :
    coverNormalizationMapOf f g j t ht ≫ coverNormalizationMap g j =
      coverNormalizationMap f j :=
  (coverGenericMap f j).normalizationMap_fromNormalization _ _ _

/-- A transition between finite normalizations over the same base is finite. -/
theorem coverNormalizationMapOf_finite [IsFinite (coverNormalizationMap f j)]
    [IsFinite (coverNormalizationMap g j)] :
    IsFinite (coverNormalizationMapOf f g j t ht) := by
  have : IsFinite (coverNormalizationMapOf f g j t ht ≫ coverNormalizationMap g j) := by
    rw [coverNormalizationMapOf_comp]
    infer_instance
  exact IsFinite.of_comp _ (coverNormalizationMap g j)

/-- Singleton fibres over a common marked base point give a singleton fibre for the
induced transition. -/
theorem coverNormalizationMapOf_unique_branch (x : Y)
    (hA : ∃! a, coverNormalizationMap f j a = x)
    (hB : ∃! b, coverNormalizationMap g j b = x)
    (b : coverNormalization g j) (hb : coverNormalizationMap g j b = x) :
    ∃! a, coverNormalizationMapOf f g j t ht a = b := by
  let k := coverNormalizationMapOf f g j t ht
  obtain ⟨a, ha, hau⟩ := hA
  obtain ⟨b₀, _, hbu⟩ := hB
  have hcomp (z : coverNormalization f j) :
      coverNormalizationMap g j (k z) = coverNormalizationMap f j z :=
    congrArg (fun (l : coverNormalization f j ⟶ Y) ↦ l z)
      (coverNormalizationMapOf_comp f g j t ht)
  refine ⟨a, (hbu _ ((hcomp a).trans ha)).trans (hbu b hb).symm, fun a' ha' ↦ ?_⟩
  exact hau a' ((hcomp a').symm.trans ((congrArg (coverNormalizationMap g j) ha').trans hb))

#print axioms coverNormalizationMapOf_finite
#print axioms coverNormalizationMapOf_unique_branch

end Generic

end

end IgusaFullLevelUniversal
