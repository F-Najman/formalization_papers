import IgusaPrimitiveChartBaseChange
import IgusaPrimitiveChartSchemeTower
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-! # Affine coordinate rings of pulled-back primitive Igusa charts -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct PowerSeries

namespace IgusaPrimitiveChart
noncomputable section

universe u

variable {A D C : Type u} [CommRing A] [CommRing D] [CommRing C] [Algebra A D]
variable {X Y : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The algebra of global sections given by the structure map to an affine base. -/
abbrev affineAlgebra : Algebra A Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom.toAlgebra

theorem affineAlgebra_finite [IsFinite f] :
    letI := affineAlgebra f
    Module.Finite A Γ(X, ⊤) := by
  let := affineAlgebra f
  exact f.moduleFinite_appTop rfl

theorem affineAlgebra_flat [IsFinite f] [Flat f] :
    letI := affineAlgebra f
    Module.Flat A Γ(X, ⊤) := by
  let := affineAlgebra f
  have : IsAffine X := isAffine_of_isAffineHom f
  rw [← RingHom.flat_algebraMap_iff]
  exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mpr f.flat_appTop

theorem affineAlgebra_spec [IsAffine X] :
    letI := affineAlgebra f
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, ⊤))) = f := by
  let := affineAlgebra f
  change X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
  simp

/-- An affine chart on the cartesian change of a finite scheme gives precisely the
tensor product of the original affine algebra with the new base ring. -/
def affineAlgebra_tensorEquiv [IsFinite f] {f' : Y ⟶ Spec (.of D)} {π : Y ⟶ X}
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap A D))))
    (e : Spec (.of C) ≅ Y) :
    letI := affineAlgebra f
    (Γ(X, ⊤) ⊗[A] D) ≃+* C := by
  let := affineAlgebra f
  have : IsAffine X := isAffine_of_isAffineHom f
  let a := X.isoSpec
  have ha := affineAlgebra_spec f
  have H' : IsPullback (π ≫ a.hom) f'
      (Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap A D))) :=
    H.of_iso (.refl _) a (.refl _) (.refl _) (by simp) (by simp) (by simpa [a] using ha.symm)
      (by simp)
  let k := e ≪≫ H'.isoPullback ≪≫ pullbackSpecIso A Γ(X, ⊤) D
  exact ((Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso k.op ≪≫
    Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

namespace FamilyPullback

/-- A pointed isomorphism to a family classified by a pullback gives a pointed pullback. -/
def ofPointedIso {S T : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom T}
    (g : T ⟶ S) (a : E'.carrier ≅ (E.baseChange g).carrier)
    (ha : a.hom ≫ (E.baseChange g).structureMap = E'.structureMap)
    (hzero : E'.zero ≫ a.hom = (E.baseChange g).zero) : FamilyPullback E' E g where
  proj := a.hom ≫ (E.baseChangeIso g).hom ≫ pullback.fst _ _
  cartesian := (E.isPullback_baseChange g).of_iso a.symm (.refl _) (.refl _) (.refl _)
    (by simp) (by rw [← ha]; simp) (by simp) (by simp)
  zero := by
    rw [← Category.assoc, hzero, EllipticCurveGeom.zero_baseChangeIso_hom_assoc,
      pullbackSection_fst]

/-- Pulling a Weierstrass equation back on its coefficients gives the pointed elliptic
family over the new base. -/
def ofWeierstrass (W : WeierstrassCurve A) [W.IsElliptic] :
    FamilyPullback (W.map (algebraMap A D)).toEllipticCurveGeom W.toEllipticCurveGeom
      (Spec.map (CommRingCat.ofHom (algebraMap A D))) where
  proj := (W.map (algebraMap A D)).toEllipticCurveGeomIso.hom ≫
    W.projModelBaseChange (algebraMap A D) ≫ W.toEllipticCurveGeomIso.inv
  cartesian := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap A D)
  zero := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange (algebraMap A D)

variable {E : EllipticCurveGeom (Spec (.of A))} {E' : EllipticCurveGeom (Spec (.of D))}
variable (P : FamilyPullback E' E (Spec.map (CommRingCat.ofHom (algebraMap A D))))
variable (p : ℕ) [Fact p.Prime] (hA : (p : Γ(Spec (.of A), ⊤)) = 0)

include P in
/-- The tensor product of the actual primitive Igusa algebra with the new base is identified
by any affine chart of the primitive divisor over that base. -/
theorem primitiveTensorEquiv (n : ℕ)
    (e : Spec (.of C) ≅ (IgusaPrimitiveDivisor.primitiveIdeal E' p
      (Scheme.natCast_eq_zero_of_hom (Spec.map (CommRingCat.ofHom (algebraMap A D))) hA) n).subscheme) :
    let f := IgusaPrimitiveDivisor.structureMap E p hA n
    letI := affineAlgebra f
    Nonempty (Γ((IgusaPrimitiveDivisor.primitiveIdeal E p hA n).subscheme, ⊤) ⊗[A] D ≃+* C) := by
  obtain ⟨hn, _⟩ := IgusaPrimitiveDivisor.finite_flat E p hA n
  obtain ⟨π, H⟩ := P.primitive_isPullback p hA n
  exact ⟨affineAlgebra_tensorEquiv _ H e⟩

end FamilyPullback
end
end IgusaPrimitiveChart
