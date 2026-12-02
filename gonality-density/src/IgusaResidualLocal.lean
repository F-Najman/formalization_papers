import IgusaDiscDescent
import IgusaPrimitiveChartAffineBaseChange

/-! # The ramification index before completion

Use a transverse Weierstrass family after a local base change of a geometric
DVR to compute the normalization and ramification index of its original
primitive divisor. All assertions concern the ring of the divisor itself.
-/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaPrimitiveChart IgusaDiscDescent IgusaResidualDisc PowerSeries
open scoped PowerSeries TensorProduct
namespace IgusaResidualLocal
noncomputable section
universe u

variable {A D : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A D]
    [IsLocalHom (algebraMap A D)] [IsAdicComplete (maximalIdeal D) D]
    [IsAlgClosed (ResidueField A)]
variable (p : ℕ) [Fact p.Prime] [CharP A p] [CharP D p] [CharP (ResidueField D) p]

/-- At every level the actual local residual algebra is a DVR. Its unique closed
point has ramification index φ(p^(r+1)) and residue degree one. -/
theorem ramification (W : WeierstrassCurve A) [W.IsElliptic]
    (hs : ((W.map (algebraMap A D)).map (residue D)).IsSupersingular p)
    (h : Irreducible (coeff (p-1) (W.map (algebraMap A D)).formalGroup.invariantDifferential))
    (r : ℕ) :
    let E := W.toEllipticCurveGeom
    let hA := Scheme.natCast_spec_eq_zero (p := p) (.of A)
    let Z := (IgusaPrimitiveDivisor.primitiveIdeal E p hA r).subscheme
    let f := IgusaPrimitiveDivisor.structureMap E p hA r
    letI := affineAlgebra f
    ∃ (_ : IsDomain Γ(Z,⊤)) (_ : IsDiscreteValuationRing Γ(Z,⊤)),
      (maximalIdeal Γ(Z,⊤)).ramificationIdx A = (p^(r+1)).totient ∧
      (maximalIdeal Γ(Z,⊤)).inertiaDeg A = 1 := by
  let V := W.map (algebraMap A D)
  let hA := Scheme.natCast_spec_eq_zero (p := p) (.of A)
  let Z := (IgusaPrimitiveDivisor.primitiveIdeal W.toEllipticCurveGeom p hA r).subscheme
  let f := IgusaPrimitiveDivisor.structureMap W.toEllipticCurveGeom p hA r
  let B := Γ(Z,⊤)
  let := affineAlgebra f
  obtain ⟨hf, hflat⟩ := IgusaPrimitiveDivisor.finite_flat W.toEllipticCurveGeom p hA r
  have : IsFinite f := hf
  have : Flat f := hflat
  have : Module.Finite A B := affineAlgebra_finite f
  have : Module.Flat A B := affineAlgebra_flat f
  have hmap : Irreducible (algebraMap A D (coeff (p-1) W.formalGroup.invariantDifferential)) := by
    rwa [W.map_formalGroup, ← FormalGroup.map_invariantDifferential, coeff_map] at h
  have : Module.FaithfullyFlat A D := faithfullyFlat_of_simple_zero hmap
  obtain ⟨i, _⟩ := exists_weierstrass_residual_chart_iso p
    (Scheme.natCast_spec_eq_zero (p := p) (.of D)) (pointedModel V) hs h r
  let P := FamilyPullback.ofWeierstrass (D := D) W
  obtain ⟨e⟩ := P.primitiveTensorEquiv p hA r i
  have H := primitive_chart_of_supersingular V p hs h r
  have := H.domain
  have := H.dvr
  have : IsDomain (B ⊗[A] D) := e.toMulEquiv.isDomain_iff.mpr H.domain
  have hv := _root_.IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  obtain ⟨hB,hvB⟩ := dvr_of_test B hv
  let : IsDomain B := hB
  let : IsDiscreteValuationRing B := hvB
  have hr := geometric_ramification (A := A) B
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  let s := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat s := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hfin : f.finrank (closedPoint A) = Module.finrank A B := by
    rw [← affineAlgebra_spec f, Scheme.Hom.finrank_comp_left_of_isIso,
      Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  exact ⟨hB, hvB, hr.1.trans (hfin.symm.trans (IgusaPrimitiveDivisor.finrank _ p hA r _)), hr.2⟩

end
end IgusaResidualLocal
