import TatePuncturedKummerSplit
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel

/-! The relative basis scheme of the Tate curve over a Kummer fraction field. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Polynomial
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom
open scoped PowerSeries TensorProduct

namespace NajmanSupersingular.YOneModel

noncomputable section
universe u

private theorem finiteSplit_tensorSquare {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    [Algebra.IsFiniteSplit L A] : Algebra.IsFiniteSplit L (A ⊗[L] A) := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L A
  let e' : A ⊗[L] A ≃ₐ[L] (Fin n → A) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[L] A) e).trans
      (Algebra.TensorProduct.piScalarRight L L A (Fin n))
  let uncurry : (Fin n → Fin n → L) ≃ₐ[L] (Fin n × Fin n → L) :=
    { (Equiv.curry (Fin n) (Fin n) L).symm with
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let ec : (Fin n → A) ≃ₐ[L] (Fin n × Fin n → L) :=
    (AlgEquiv.piCongrRight (fun _ : Fin n ↦ e)).trans uncurry
  exact Algebra.IsFiniteSplit.of_algEquiv (e'.trans ec).symm

private theorem tateFieldSections_isFiniteSplit_of_Spec {L A : Type u} [Field L]
    [CommRing A] [Algebra L A] (h : Algebra.IsFiniteSplit L A) :
    let := tateFieldSectionsAlgebra (Spec.algebraMap L A)
    Algebra.IsFiniteSplit L Γ(Spec (.of A), ⊤) := by
  let f := Spec.algebraMap L A
  let := tateFieldSectionsAlgebra f
  let e := Scheme.ΓSpecIso (.of A)
  let eA : Γ(Spec (.of A), ⊤) ≃ₐ[L] A :=
    { e.commRingCatIsoToRingEquiv with
      commutes' x := by
        change (((Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop) ≫ e.hom) x = (algebraMap L A) x
        rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        rfl }
  exact Algebra.IsFiniteSplit.of_algEquiv eA.symm

set_option backward.isDefEq.respectTransparency false in
private theorem tateFieldSections_isFiniteSplit_tensorSquare {L : Type*} [Field L]
    {T : Scheme} (t : T ⟶ Spec (.of L)) [IsFinite t]
    (h : let := tateFieldSectionsAlgebra t; Algebra.IsFiniteSplit L Γ(T, ⊤)) :
    let := tateFieldSectionsAlgebra (pullback.fst t t ≫ t)
    Algebra.IsFiniteSplit L Γ(pullback t t, ⊤) := by
  let A := Γ(T, ⊤)
  let := tateFieldSectionsAlgebra t
  have : IsAffine T := isAffine_of_isAffineHom t
  have ht : t = T.isoSpec.hom ≫ Spec.algebraMap L A := by
    rw [Spec.algebraMap, show algebraMap L A = ((Scheme.ΓSpecIso (.of L)).inv ≫ t.appTop).hom from rfl,
      CommRingCat.ofHom_hom, Spec.map_comp, Scheme.isoSpec_hom,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨i, _, hi⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct t t
    (.of L) (.of A) (.of A) (Iso.refl _) T.isoSpec T.isoSpec (by simpa using ht) (by simpa using ht)
  have hc : i.inv ≫ (pullback.fst t t ≫ t) = Spec.algebraMap L (A ⊗[L] A) := by
    rw [pullback.condition, ← Category.assoc, hi, Category.assoc]
    nth_rw 1 [ht]
    rw [Iso.inv_hom_id_assoc, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hh : i.hom ≫ Spec.algebraMap L (A ⊗[L] A) = pullback.fst t t ≫ t := by
    rw [← hc, Iso.hom_inv_id_assoc]
  have hs : Algebra.IsFiniteSplit L A := h
  exact tateFieldSections_isFiniteSplit_of_iso _ _ i hh
    (tateFieldSections_isFiniteSplit_of_Spec (finiteSplit_tensorSquare (L := L) (A := A)))

/-- When all the (N)-torsion is split over the field, the relative full marking scheme is
split. It is the open subscheme of the square of the torsion on which the universal pair
is a basis; the ambient scheme is finite and discrete. -/
theorem tateNaiveBasis_isFiniteSplit_of_torsion {L : Type*} [Field L]
    (E : EllipticCurveGeom (Spec (.of L))) (N : ℕ) [NeZero N]
    (h : let t := (E.torsion (N : ℤ)).X.hom
         let := tateFieldSectionsAlgebra t
         Algebra.IsFiniteSplit L Γ((E.torsion (N : ℤ)).X.left, ⊤)) :
    let C := naiveLocusOver (E.torsionPairHom N)
    let := tateFieldSectionsAlgebra C.hom
    Algebra.IsFiniteSplit L Γ(C.left, ⊤) := by
  let T := (E.torsion (N : ℤ)).X
  let U := T ⊗ T
  let C := naiveLocusOver (E.torsionPairHom N)
  let i := (naiveLocusι (E.torsionPairHom N)).left
  have : IsFinite T.hom := E.isFinite_torsion_hom (by exact_mod_cast NeZero.ne N)
  have : IsFinite U.hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsLocallyArtinian U.left := IsLocallyArtinian.of_locallyQuasiFinite U.hom
  have : IsOpenImmersion i :=
    inferInstanceAs (IsOpenImmersion (naiveLocusOpens (E.torsionPairHom N)).ι)
  have : IsClosedImmersion i := .of_isPreimmersion _ (isClosed_discrete _)
  have hh := tateFieldSections_isFiniteSplit_tensorSquare T.hom h
  exact tateFieldSections_isFiniteSplit_of_closedImmersion U.hom C.hom i
    (Over.w (naiveLocusι (E.torsionPairHom N))) (by
      simpa only [U, Over.tensorObj_hom, Over.tensorObj_left] using hh)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The basis scheme of the punctured Tate curve after adjoining the period root splits
over the actual Kummer fraction field. -/
theorem tateKummerFraction_naiveBasis_isFiniteSplit
    (N : ℕ) [NeZero N] (R : Type) [CommRing R] [IsDomain R]
    [Algebra (PrimeToLevelRing N) R] {F : Type} [Field F] (f : R →+* F)
    (hf : Function.Injective f) (ζ : Rˣ) (hζ : (cyclotomic N R).IsRoot (ζ : R)) :
    let E := (tateKummerFractionCurve R N (NeZero.ne N)).toEllipticCurveGeom
    let C := naiveLocusOver (E.torsionPairHom N)
    let := tateFieldSectionsAlgebra C.hom
    Algebra.IsFiniteSplit (FractionRing R⟦X⟧) Γ(C.left, ⊤) := by
  classical
  apply tateNaiveBasis_isFiniteSplit_of_torsion
  let W := tateKummerFractionCurve R N (NeZero.ne N)
  let g := (W.toEllipticCurveGeom.torsion (N : ℤ)).X.hom
  let := tateFieldSectionsAlgebra g
  have hNint : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : IsFinite g := W.toEllipticCurveGeom.isFinite_torsion_hom hNint
  have hN : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ)
  have hUnit : IsUnit (N : R) := by
    simpa only [map_natCast] using hN.map (algebraMap (PrimeToLevelRing N) R)
  obtain ⟨s⟩ : Nonempty (Spec (.of (FractionRing R⟦X⟧))) := inferInstance
  apply tateFieldSections_isFiniteSplit_of_card g s
  rw [W.toEllipticCurveGeom.finrank_torsion_hom hNint s, Int.natAbs_natCast]
  change N ^ 2 ≤ Nat.card (𝟙_ (Over (Spec (.of (FractionRing R⟦X⟧)))) ⟶
    (W.toEllipticCurveGeom.torsion (N : ℤ)).X)
  rw [Nat.card_congr (W.toEllipticCurveGeomTorsionPointsMulEquiv (N : ℤ)).toEquiv]
  change N ^ 2 ≤ Nat.card (Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ))
  exact (natCard_tateKummerFractionCurve_torsion f hf N hUnit ζ hζ).ge

#print axioms tateNaiveBasis_isFiniteSplit_of_torsion
#print axioms tateKummerFraction_naiveBasis_isFiniteSplit

end
end NajmanSupersingular.YOneModel
