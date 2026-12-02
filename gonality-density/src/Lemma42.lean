import Lemma42JacobianFibre
import Lemma42Kernel
import Lemma42GoodCurve
import DensityMordellLangSpreadCommutative

/-! # Lemma 4.2 for the reduction of a specified inclusion on abelian models -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

set_option maxHeartbeats 2000000

variable {S U C : Scheme.{u}} (p : C ⟶ S) (s : U ⟶ S)
  [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyConnected p]
  [HasPicardScheme p] [HasPicardComponent p 0] [HasPicardComponent (pullback.fst s p) 0]
  [IsClosedImmersion (picardComponentι p 0).left]

/-- The actual map from the prescribed subgroup fibre to the Picard scheme of
the curve fibre, translated by a point of its degree-d Picard component. -/
def translatedReduction {G : Grp (Over S)} (i : G ⟶ Grp.mk (picardComponent p 0))
    {d : ℤ} [HasPicardComponent (pullback.fst s p) d]
    (x : 𝟙_ (Over U) ⟶ picardComponent (pullback.fst s p) d) :
    ((Over.pullback s).mapGrp.obj G).X ⟶ picardScheme (pullback.fst s p) :=
  ((jacobianFibreHom p s i).hom.hom ≫ picardComponentι (pullback.fst s p) 0) ≫
    (leftTranslation (x ≫ picardComponentι (pullback.fst s p) d)).hom

set_option backward.isDefEq.respectTransparency false in
theorem translatedReduction_eq {G : Grp (Over S)} (i : G ⟶ Grp.mk (picardComponent p 0))
    {d : ℤ} [HasPicardComponent p d] [HasPicardComponent (pullback.fst s p) d]
    (x : 𝟙_ (Over U) ⟶ (Over.pullback s).obj (picardComponent p d)) :
    translatedReduction p s i (d := d) (x ≫ (picardDegreeComponentBaseChangeIso p s d).inv) =
      fibreTranslate p s i.hom.hom (d := d) x := by
  unfold translatedReduction fibreTranslate
  rw [jacobianFibreHom_comp_picard, Category.assoc x, picardDegreeComponentBaseChangeIso_inv_comp_ι]

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "sη" => Spec.algebraMap R K
local notation "s₀" => Spec.algebraMap R (IsLocalRing.ResidueField R)

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  [IsProper f] [RelativeDimensionLE 1 f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
  [HasPicardScheme f] [IsSeparated (picardScheme f).hom] [HasPicardComponent f 0]
  [IsProper (picardComponent f 0).hom] [Smooth (picardComponent f 0).hom]
  [IsClosedImmersion (picardComponentι f 0).left]

attribute [local instance] hasPicardComponent_baseChange_degree

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.2 given the good model of the prescribed subgroup and an extension
of its generic inclusion. The kernel is the group scheme kernel with target
the intrinsic Jacobian of the special curve. The unique-fibre statement in
`HasDivisorFamily` holds on every test scheme, including geometric points. -/
theorem lemma42_of_abelian_model
    (A : AbelianScheme (Spec (.of R))) (i : Grp.mk A.toOver ⟶ Grp.mk (picardComponent f 0))
    [IsClosedImmersion ((Over.pullback sη).map i.hom.hom).left]
    {d : ℕ} [HasPicardComponent f (d : ℤ)]
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (pullback.fst sη f) (d : ℤ))
    {H : Over (Spec (.of R))} [IsProper H.hom]
    (r : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (hd : d < geometricGonality (pullback.fst s₀ f))
    (hgen : Set.range (translatedReduction f sη i (d := (d : ℤ)) x).left ⊆
      Set.range (baseChangedAbel f sη (d := d) (H := H) r).left) :
    IsFinite (kernel (jacobianFibreHom f s₀ i)).X.hom ∧
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ picardComponent f (d : ℤ),
      fibreSection sη a ≫ (picardDegreeComponentBaseChangeIso f sη (d : ℤ)).inv = x ∧
      let x₀ := fibreSection s₀ a ≫ (picardDegreeComponentBaseChangeIso f s₀ (d : ℤ)).inv
      let b := translatedReduction f s₀ i (d := (d : ℤ)) x₀
      (∃ w, w ≫ baseChangedAbel f s₀ (d := d) (H := H) r = b) ∧
      HasDivisorFamily (pullback.fst s₀ f) d b := by
  let G := Grp.mk A.toOver
  let Gη := (Over.pullback sη).mapGrp.obj G
  have : IsProper Gη.X.hom := inferInstanceAs (IsProper (pullback.snd A.toOver.hom sη))
  have : GeometricallyIntegral Gη.X.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd A.toOver.hom sη))
  have : IsCommMonObj Gη.X := isCommMonObj_of_isProper_of_geometricallyIntegral Gη.X
  have : IsCommMonObj A.toOver := isCommMonObj_of_commutative_genericFibre (IsFractionRing.injective R K) G
  have hk := isFinite_specialKernel_of_genericMono (R := R) (K := K) i
  refine ⟨finiteKernel_jacobianFibreHom f s₀ i hk, ?_⟩
  let e := picardDegreeComponentBaseChangeIso f sη (d : ℤ)
  let aη := x ≫ e.hom
  have hx : aη ≫ e.inv = x := by simp [aη]
  have hg : Set.range (fibreTranslate f sη i.hom.hom (d := (d : ℤ)) aη).left ⊆
      Set.range (baseChangedAbel f sη (d := d) (H := H) r).left := by
    rw [← translatedReduction_eq f sη i aη]
    change Set.range (translatedReduction f sη i (d := (d : ℤ)) (aη ≫ e.inv)).left ⊆ _
    rw [hx]
    exact hgen
  obtain ⟨a, ha, hw, hD⟩ := marked_translate_divisor_family f A i.hom.hom aη r hd hg
  refine ⟨a, ?_, ?_⟩
  · rw [ha]
    exact hx
  · dsimp only
    rw [translatedReduction_eq]
    exact ⟨hw, hD⟩

end
end Lemma42

#print axioms Lemma42.lemma42_of_abelian_model
