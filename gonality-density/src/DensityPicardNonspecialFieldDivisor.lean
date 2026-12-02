import DensityAbelFamily
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# The genus-degree Abel chart on geometric fibres

A nonspecial rank-one line bundle on a field extension of a smooth proper
geometrically integral curve has an actual relative Cartier divisor of degree
the genus. This divisor represents the line bundle's fppf Picard class.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme
open AlgebraicGeometry.Scheme.Modules (cohomologyZeroBaseLinearEquiv_apply)
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

/-- The line bundle `𝒪(D)` carried by the actual relative effective divisor. -/
def effectiveDivisorAssociatedLineBundle {S X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [RelativeDimensionLE 1 f] {T : Over S} {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)) :
    InvertibleSheaf (pullback T.hom f) :=
  ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property).isEffectiveCartier
    |>.toInvertibleSheaf |>.dual

/-- The Abel class is the fppf Picard class of the actual associated line bundle. -/
theorem effectiveDivisorPicardClass_eq_associatedLineBundle {S X : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [RelativeDimensionLE 1 f] {T : Over S} {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T)) :
    effectiveDivisorPicardClass f D =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk
          (effectiveDivisorAssociatedLineBundle f D))) := by
  unfold effectiveDivisorPicardClass effectiveDivisorAssociatedLineBundle
  dsimp only
  rw [← LineBundleClass.inv_mk]

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

local notation "c" => C ↘ Spec (CommRingCat.of k)

variable (K : Type u) [Field K] [Algebra k K]

local notation "s" => Spec.algebraMap k K
local notation "Y" => pullback s c

local instance : (Y).Over (Spec (.of K)) := ⟨pullback.fst s c⟩

set_option backward.isDefEq.respectTransparency false in
/-- A nonspecial line bundle with exactly one section is the actual `𝒪(D)` of a
genus-degree relative effective Cartier divisor on the base-changed curve. -/
theorem exists_genusDegreeDivisor_with_lineBundleClass_eq
    (L : InvertibleSheaf Y)
    (h₀ : finrank K (Scheme.Modules.Cohomology L.obj 0) = 1)
    (h₁ : Subsingleton (Scheme.Modules.Cohomology L.obj 1)) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor c (C.genus k)).toFunctor.obj (op (Over.mk s)),
      LineBundleClass.mk (effectiveDivisorAssociatedLineBundle c D) = LineBundleClass.mk L := by
  let t := Y ↘ Spec (.of K)
  have ht : IsProper t := inferInstanceAs (IsProper (pullback.fst s c))
  have hSmooth : SmoothOfRelativeDimension 1 t :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s c).flip inferInstance
  have hGeom : GeometricallyIntegral t :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s c).flip inferInstance
  have hInt : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton t
  let _ : Nontrivial (Scheme.Modules.Cohomology L.obj 0) := by
    by_contra! htriv
    rw [Module.finrank_zero_of_subsingleton] at h₀
    exact Nat.zero_ne_one h₀
  obtain ⟨a, ha⟩ := exists_ne (0 : Scheme.Modules.Cohomology L.obj 0)
  let v := cohomologyZeroEquiv L.obj a
  have hv : v ≠ 0 := by
    intro hz
    apply ha
    apply (cohomologyZeroEquiv L.obj).injective
    exact hz.trans (by
      rw [← cohomologyZeroBaseLinearEquiv_apply K Y]
      exact (map_zero _).symm)
  have euler : L.eulerDegree K = (C.genus k : ℤ) := by
    have hC : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
    let _ := h₁
    have hcoho : finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) =
        finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
      finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth
        (IsPullback.of_hasPullback s c).flip
    rw [InvertibleSheaf.eulerDegree_eq_finrank_sub, h₀, Module.finrank_zero_of_subsingleton,
      finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral, hcoho, Scheme.genus_def]
    omega
  have hFin := Scheme.Modules.finiteDimensional_cohomology_zero_trivial_of_universallyClosed K Y
  obtain ⟨I, hI, hClass, hDeg⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero K v hv
  have hRel : I.IsRelativeEffectiveCartier (pullback.fst s c) := ⟨hI, inferInstance⟩
  have hRank : (I.subschemeι ≫ pullback.fst s c).finrank = fun _ ↦ C.genus k := by
    funext x
    rw [Subsingleton.elim x default]
    exact_mod_cast hDeg.symm.trans euler
  let D : (relativeEffectiveCartierDegreeSubfunctor c (C.genus k)).toFunctor.obj (op (Over.mk s)) :=
    ⟨⟨I, (mem_relativeEffectiveCartierSubfunctor_obj_iff c).mpr hRel⟩, hRank⟩
  refine ⟨D, ?_⟩
  change LineBundleClass.mk hI.toInvertibleSheaf.dual = _
  rw [← LineBundleClass.inv_mk, hClass, inv_inv]

/-- The fppf class of a nonspecial rank-one line bundle lies in the image of
the actual genus-degree divisor functor. -/
theorem exists_genusDegreeDivisor_of_nonspecial_lineBundle
    (L : InvertibleSheaf Y)
    (h₀ : finrank K (Scheme.Modules.Cohomology L.obj 0) = 1)
    (h₁ : Subsingleton (Scheme.Modules.Cohomology L.obj 1)) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor c (C.genus k)).toFunctor.obj (op (Over.mk s)),
      effectiveDivisorPicardClass c D =
        (relativePicardToFppfSheaf c).app (op (Over.mk s))
          (relativePicardAddPresheafMk c (op (Over.mk s)) (LineBundleClass.mk L)) := by
  obtain ⟨D, hD⟩ := exists_genusDegreeDivisor_with_lineBundleClass_eq K L h₀ h₁
  exact ⟨D, by rw [effectiveDivisorPicardClass_eq_associatedLineBundle, hD]⟩

#print axioms effectiveDivisorPicardClass_eq_associatedLineBundle
#print axioms exists_genusDegreeDivisor_with_lineBundleClass_eq
#print axioms exists_genusDegreeDivisor_of_nonspecial_lineBundle

end

end GonalityDensity
