import Theorem12ArithmeticFullOpenFunctionField
import Theorem12OpenSpecializationLocal

/-! Specialization to an integral open component of the smooth special fibre. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing A] [Algebra R A]

local notation "κ" => Ideal.ResidueField (maximalIdeal R)
local notation "C" => specialFibreRing (R := R) (A := A)
local notation "Kg" => FractionRing R
local notation "Fg" => FractionRing A

variable {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (.of ((maximalIdeal R).ResidueField)))]
variable (i : Y ⟶ Spec (.of ((maximalIdeal R).Fiber A))) [IsOpenImmersion i]
variable (hi : i ≫ Spec.algebraMap (maximalIdeal R).ResidueField ((maximalIdeal R).Fiber A) =
  (Y ↘ Spec (.of ((maximalIdeal R).ResidueField))))

private abbrev q : PrimeSpectrum C := i (genericPoint Y)

private instance prime_q : (q i).asIdeal.IsPrime := (q i).isPrime

private def specialComponentFunctionFieldEquiv :
    Localization.AtPrime (q i).asIdeal ≃ₐ[κ] Y.functionField := by
  let _ : (Spec (.of C)).Over (Spec (.of κ)) := ⟨Spec.algebraMap κ C⟩
  let _ : i.IsOver (Spec (.of κ)) := ⟨hi⟩
  exact (specStalkAlgebraEquiv (k := κ) (q i)).symm.trans
    (i.stalkAlgEquivOfIsOpenImmersion κ (genericPoint Y))

include hi in
private theorem isField_atSpecialComponent :
    IsField (Localization.AtPrime (q i).asIdeal) :=
  (specialComponentFunctionFieldEquiv i hi).toRingEquiv.isField (Field.toIsField _)

private abbrev V := verticalRing (q i).asIdeal

private abbrev residueComparison :=
  letI := vertical_isLocalHom (q i).asIdeal (isField_atSpecialComponent i hi)
  letI := specialLocalizationAlgebra (q i).asIdeal
  (verticalResidueEquiv_overResidue (q i).asIdeal (isField_atSpecialComponent i hi)).toRingEquiv.trans
    (specialComponentFunctionFieldEquiv i hi).toRingEquiv

set_option maxRecDepth 1024 in
private theorem residueComparison_commutes :
    letI := vertical_isLocalHom (q i).asIdeal (isField_atSpecialComponent i hi)
    (residueComparison i hi).toRingHom.comp (algebraMap (ResidueField R) (ResidueField (V i))) =
      (algebraMap κ Y.functionField).comp
        (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toRingHom := by
  let _ := vertical_isLocalHom (q i).asIdeal (isField_atSpecialComponent i hi)
  let _ := specialLocalizationAlgebra (q i).asIdeal
  apply RingHom.ext
  intro a
  let e₁ := verticalResidueEquiv_overResidue (q i).asIdeal (isField_atSpecialComponent i hi)
  let e₂ := specialComponentFunctionFieldEquiv i hi
  calc
    _ = e₂ (e₁ (algebraMap (ResidueField R) (ResidueField (V i)) a)) := rfl
    _ = e₂ (algebraMap (ResidueField R) (Localization.AtPrime (q i).asIdeal) a) :=
      congrArg e₂ (e₁.commutes a)
    _ = e₂ (algebraMap κ (Localization.AtPrime (q i).asIdeal)
        ((TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm a)) := rfl
    _ = _ := e₂.commutes _

variable [IsDomain A] [IsNoetherianRing A] [Module.Flat R A]
  [Algebra (FractionRing R) (FractionRing A)] [IsScalarTower R (FractionRing R) (FractionRing A)]

include hi in
/-- Gonality specializes to an integral open component in the smooth closed fibre of
an integral affine model with algebraically closed residue constants. -/
theorem affineComponent_gonality_le [IsAlgClosed (ResidueField R)]
    (hgen : IsFunctionField Kg Fg) (hsp : IsFunctionField κ Y.functionField) :
    gonality κ Y.functionField ≤ gonality Kg Fg := by
  let hQ := isField_atSpecialComponent i hi
  obtain ⟨hDom, hDVR⟩ := vertical_dvr (q i).asIdeal hQ
  let _ := hDom
  let _ := hDVR
  let _ := vertical_isLocalHom (q i).asIdeal hQ
  let _ := vertical_isFractionRing (q i).asIdeal
  let _ : IsScalarTower R (V i) Fg := IsScalarTower.to₁₃₄ R A (V i) Fg
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let h := Theorem12.OpenSpecialization.gonality_eq_of_equiv_equiv
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toRingEquiv
    (residueComparison i hi) (residueComparison_commutes i hi)
  have hL : IsFunctionField (ResidueField R) (ResidueField (V i)) :=
    gonality_pos_iff.mp (h ▸ gonality_pos hsp)
  rw [← h]
  exact Theorem12.OpenSpecialization.gonality_residue_le_of_localDVR
    (K := Kg) (F := Fg) π (vertical_uniformizer (q i).asIdeal hQ hπ) hgen hL TauCeti.isIntegrallyClosedIn_of_isAlgClosed

#print axioms affineComponent_gonality_le

end

section Scheme

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAlgClosed (ResidueField R)]
variable {X Y : Scheme.{u}} [IsAffine X] [IsIntegral X] (f : X ⟶ Spec (.of R))
  [SmoothOfRelativeDimension 1 f]

local notation "Kg" => FractionRing R
local notation "κ" => Ideal.ResidueField (maximalIdeal R)
local notation "Xg" => pullback f (Spec.algebraMap R Kg)
local notation "Xs" => pullback f (Spec.algebraMap R κ)

variable [IsIntegral (pullback f (Spec.algebraMap R (FractionRing R)))]
  [IsIntegral Y] [Y.Over (Spec (.of ((maximalIdeal R).ResidueField)))]

/-- On a smooth affine curve over a DVR with algebraically closed residue field, the gonality
of the generic fibre bounds that of every integral open component of the special fibre. -/
theorem smoothAffine_generic_gonality_ge (j : Y ⟶ Xs) [IsOpenImmersion j]
    (hj : j ≫ (genericFiber R κ f).hom = (Y ↘ Spec (.of κ)))
    (hsp : IsFunctionField κ Y.functionField) :
    letI : Scheme.Over Xg (Spec (.of Kg)) := ⟨(genericFiber R Kg f).hom⟩
    gonality κ Y.functionField ≤ gonality Kg (Scheme.functionField Xg) := by
  let _ : Scheme.Over Xg (Spec (.of Kg)) := ⟨(genericFiber R Kg f).hom⟩
  let A := Γ(X, ⊤)
  let _ : Algebra R A := f.sectionsAlgebra ⊤
  let _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  let _ : Module.Flat R A := arithmeticSections_flat f
  let _ : Algebra Kg (FractionRing A) := FractionRing.liftAlgebra R (FractionRing A)
  let _ : IsScalarTower R Kg (FractionRing A) :=
    .of_algebraMap_eq fun r ↦
      (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R (FractionRing A)) r).symm
  obtain ⟨es, hes⟩ := exists_affineFibreIso f κ
  obtain ⟨eg, heg⟩ := exists_affineFibreIso f Kg
  let _ : (Spec (.of (Kg ⊗[R] A))).Over (Spec (.of Kg)) := ⟨Spec.algebraMap Kg _⟩
  let _ : eg.inv.IsOver (Spec (.of Kg)) := ⟨heg⟩
  let e := (AlgEquiv.ofRingEquiv (f := eg.inv.functionFieldEquiv)
    (eg.inv.functionFieldMap_algebraMap Kg)).trans (genericTensorFunctionFieldEquiv R A)
  have he : gonality Kg (Scheme.functionField Xg) = gonality Kg (FractionRing A) := e.gonality_eq
  have hg : SmoothOfRelativeDimension 1 (genericFiber R Kg f).hom :=
    MorphismProperty.of_isPullback (isPullback_genericFiber R Kg f) (inferInstanceAs
      (SmoothOfRelativeDimension 1 f))
  let _ : LocallyOfFiniteType (Xg ↘ Spec (.of Kg)) :=
    let _ := hg
    inferInstanceAs (LocallyOfFiniteType (genericFiber R Kg f).hom)
  have hgen : IsFunctionField Kg (Scheme.functionField Xg) :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff Kg).mpr
      (by
        let _ := hg
        let _ : Nonempty (genericFiber R Kg f).left := inferInstanceAs (Nonempty (↑(Xg : Scheme.{u}) : Type u))
        exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension (genericFiber R Kg f).hom)
  have hgen' : IsFunctionField Kg (FractionRing A) :=
    gonality_pos_iff.mp (he ▸ gonality_pos hgen)
  have hjs : (j ≫ es.hom) ≫ Spec.algebraMap κ (κ ⊗[R] A) = (Y ↘ Spec (.of κ)) := by
    rw [← hes, Category.assoc, Iso.hom_inv_id_assoc]
    exact hj
  rw [he]
  exact affineComponent_gonality_le (j ≫ es.hom) hjs hgen' hsp

#print axioms smoothAffine_generic_gonality_ge

end Scheme

end TheoremTwelve.ArithmeticFull
