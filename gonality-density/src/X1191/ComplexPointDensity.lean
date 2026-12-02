import X1191.RationalOpen
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Closed points of a scheme locally of finite type over a field lift to any
algebraically closed extension. At level 191 the upper half-plane therefore
has dense image in the rational modular open via Tate normal form. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open _root_.UpperHalfPlane

namespace X1191.ComplexPointDensity

universe u
noncomputable section

variable {k C : Type u} [Field k] [Field C] [Algebra k C] [IsAlgClosed C]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- A closed point of a locally finite type scheme over a field has a point over
any algebraically closed extension, compatible with the structure morphism. -/
theorem exists_point_over_closed (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ p : Spec (.of C) ⟶ X,
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C)) ∧
      p (IsLocalRing.closedPoint C) = x := by
  let φ := Spec.preimage (X.fromSpecResidueField x ≫ f)
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hφ : φ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff]
    simpa only [φ, Spec.map_preimage] using hfin
  let := φ.hom.toAlgebra
  let : Module.Finite k (X.residueField x) := hφ
  let ι : X.residueField x →ₐ[k] C := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ X.fromSpecResidueField x, ?_, X.fromSpecResidueField_apply x _⟩
  rw [Category.assoc, ← show Spec.map φ = X.fromSpecResidueField x ≫ f from Spec.map_preimage _,
    ← Spec.map_comp]
  congr 1
  ext a
  exact ι.commutes a

/-- The image of the geometric points over an algebraically closed extension is
dense in a scheme locally of finite type over the base field. -/
theorem denseRange_geometric_points :
    DenseRange (fun p : {p : Spec (.of C) ⟶ X //
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C))} ↦ p.val (IsLocalRing.closedPoint C)) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  apply Dense.mono _ (dense_iff_closure_eq.mpr (closure_closedPoints (X := X)))
  intro x hx
  obtain ⟨p, hp, hpx⟩ := exists_point_over_closed (C := C) f x hx
  exact ⟨⟨p, hp⟩, hpx⟩

/-- The Tate-normal-form complex point attached to a period in the upper half-plane,
viewed as a point of the underlying space over the rationals. -/
def uniformizedPoint (τ : ℍ) : Y :=
  (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))
    (gamma1QuotientEquivYOnePoints 191 (by decide) ⟦τ⟧)) (IsLocalRing.closedPoint ℂ)

/-- The upper half-plane surjects onto the complex points, whose images are
Zariski dense in the rational open. -/
theorem denseRange_uniformizedPoint : DenseRange uniformizedPoint := by
  have := RationalOpen.smooth_curve
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of ℚ))
  apply Dense.mono _ (denseRange_geometric_points (C := ℂ) (Y ↘ Spec (.of ℚ)))
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨z, hz⟩ := (gamma1QuotientEquivYOnePoints 191 (by decide)).surjective (p ≫ prod.snd)
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep z
  refine ⟨τ, ?_⟩
  change uniformizedPoint τ = p (IsLocalRing.closedPoint ℂ)
  unfold uniformizedPoint
  rw [hz, ← hp]
  apply congrArg (fun g : Spec (.of ℂ) ⟶ Y ↦ g (IsLocalRing.closedPoint ℂ))
  change prod.lift (p ≫ prod.fst) (p ≫ prod.snd) = p
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]

#print axioms denseRange_uniformizedPoint

end
end X1191.ComplexPointDensity
