import IgusaPrescribedNormalizedFunction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange

/-! # The translation quotient of a common split principal function -/
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory MonObj
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
namespace IgusaPrescribedPairing
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (E : WeierstrassCurve R) [E.IsElliptic] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
private abbrev Eκ := E.map (residue R)
private abbrev EF := E.map (algebraMap R F)
private abbrev ki := E.projModelBaseChange (residue R)
private abbrev kj := E.projModelBaseChange (algebraMap R F)
variable {L k : Type u} [Field L] [IsSepClosed L] [Field k] [IsSepClosed k]
variable (j : F →+* L) (s : ResidueField R →+* k)
variable (N : ℕ) [NeZero N]
private abbrev T {B : Type u} [Field B] (V : WeierstrassCurve B) [V.IsElliptic] :=
  Submodule.torsionBy ℤ V.toAffine.Point (N : ℤ)
abbrev rootValue {B : Type u} [Field B] [IsSepClosed B] {D : Type u} [Field D]
    (V : WeierstrassCurve D) [V.IsElliptic] (f : D →+* B) (h : (N : B) ≠ 0) (P Q : T N V) :=
  weilPairing (V.map f) N h (V.torsionMapAlong f N P) (V.torsionMapAlong f N Q)

/-- A split Weil divisor realized by horizontal sections on the trait has
the same prescribed Weil value on its two geometric fibres. -/
theorem weilPairing_specializes_of_splitTrait
    (hn : ((N : ℤ) : F) ≠ 0) (hn' : ((N : ℤ) : ResidueField R) ≠ 0)
    (hL : (N : L) ≠ 0) (hk : (N : k) ≠ 0)
    (S : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk E.projModelOver)
    (P Q : T N (EF E F)) (P' Q' : T N (Eκ E))
    (hP : projModelSectionBaseChange E (algebraMap R F) S = projModelSectionOfPoint (EF E F) P)
    (hP' : projModelSectionBaseChange E (residue R) S = projModelSectionOfPoint (Eκ E) P')
    (D : (EF E F).toAffine.Point) (D' : (Eκ E).toAffine.Point)
    (hD : (N : ℤ) • D = Q) (hD' : (N : ℤ) • D' = Q')
    (hs : ∀ A : ((EF E F).map j).toAffine.Point, (N : ℤ) • A = 0 →
      ∃ B : (EF E F).toAffine.Point, (N : ℤ) • B = 0 ∧ Point.mapAlong j j.injective B = A)
    (hs' : ∀ A : ((Eκ E).map s).toAffine.Point, (N : ℤ) • A = 0 →
      ∃ B : (Eκ E).toAffine.Point, (N : ℤ) • B = 0 ∧ Point.mapAlong s s.injective B = A)
    (I J : E.projModel.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIg : (I.comap (kj E F)).IsEffectiveCartier) (hJg : (J.comap (kj E F)).IsEffectiveCartier)
    (hIs : (I.comap (ki E)).IsEffectiveCartier) (hJs : (J.comap (ki E)).IsEffectiveCartier)
    (hG : projModelCartierToAffineDivisor (EF E F) (hIg.toCartierDivisor - hJg.toCartierDivisor) =
      splitWeilDivisor (EF E F) hn D)
    (hC : projModelCartierToAffineDivisor (Eκ E) (hIs.toCartierDivisor - hJs.toCartierDivisor) =
      splitWeilDivisor (Eκ E) hn' D')
    (ζ : rootsOfUnity N R)
    (hζ : rootValue N (EF E F) j hL P Q = Additive.ofMul
      (restrictRootsOfUnity (j.comp (algebraMap R F)) N ζ)) :
    rootValue N (Eκ E) s hk P' Q' =
      Additive.ofMul (restrictRootsOfUnity (s.comp (residue R)) N ζ) := by
  obtain ⟨f,hf⟩ := exists_principal_eq_splitWeilDivisor (EF E F) hn hD
    ((Submodule.mem_torsionBy_iff _ _).mp Q.property) (natCard_splitTorsion_of_surjective (EF E F) j hn hs)
  obtain ⟨g,hg⟩ := exists_projModelVerticalUnit E F f
  have H := hg.trans hf
  have H' := (projModel_affine_principal_specializes E F I J hI hJ hIg hJg hIs hJs g
    (H.trans hG.symm)).trans hC
  let G := FunctionField.map (EF E F).toAffine j
  let C := FunctionField.map (Eκ E).toAffine s
  apply weilPairing_specializes_of_principalUnit ((EF E F).map j) ((Eκ E).map s) hL hk
    _ _ _ _ (j.comp (algebraMap R F)) (s.comp (residue R)) (projModelVerticalBaseMap E)
    (G.comp (projModelVerticalGenericEmbedding E F)) (C.comp (projModelVerticalReduction E))
    (G.injective.comp (projModelVerticalGenericEmbedding_injective E F)) _ _
    (projModelTranslation_verticalStalk E S) g _ _
    (psiFunctionField_ne_zero _ (by simpa using hL)) (psiFunctionField_ne_zero _ (by simpa using hk))
    _ _ ζ hζ
  · rw [RingHom.comp_assoc, projModelVerticalGenericEmbedding_comp_baseMap, ← RingHom.comp_assoc, FunctionField.map_comp_algebraMap, RingHom.comp_assoc]
  · rw [RingHom.comp_assoc, projModelVerticalReduction_comp_baseMap, ← RingHom.comp_assoc, FunctionField.map_comp_algebraMap, RingHom.comp_assoc]
  · change G (projModelVerticalGenericEmbedding E F _) = _
    rw [projModelVerticalGenericEmbedding_translate E S F _ hP]
    exact FunctionField.map_translation _ j _ _
  · change C (projModelVerticalReduction E _) = _
    rw [projModelVerticalReduction_translate E S _ hP']
    exact FunctionField.map_translation _ s _ _
  · have hmap := principal_map_eq_weilPairingDivisor_of_split (EF E F) j hn hD hs H
    rw [WeierstrassCurve.coe_torsionMapAlong_apply]
    convert hmap using 2
    exact Units.ext rfl
  · have hmap := principal_map_eq_weilPairingDivisor_of_split (Eκ E) s hn' hD' hs' H'
    rw [WeierstrassCurve.coe_torsionMapAlong_apply]
    convert hmap using 2
    exact Units.ext rfl

#print axioms weilPairing_specializes_of_splitTrait
end
end IgusaPrescribedPairing

