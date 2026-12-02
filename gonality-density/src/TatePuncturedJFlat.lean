import TatePuncturedCanonicalModel
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flatness of the punctured Tate j-map

The infinity coordinate on the projective j-line pulls back to the integral
Tate series 1/j(q). Substitution by that series is an automorphism of the
formal disk. Completing a Noetherian polynomial ring, applying this change of
coordinate and then inverting the disk parameter gives a flat morphism.
-/

open AlgebraicGeometry CategoryTheory Limits PowerSeries
open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial PowerSeries

namespace NajmanSupersingular.YOneModel

noncomputable section

private theorem polynomialPoint_zero_eq_one_reciprocal {B A : Type}
    [CommRing B] [CommRing A] (f : B →+* A) (u : Aˣ) :
    projectiveLine.polynomialPoint B f 0 (u : A) =
      projectiveLine.polynomialPoint B f 1 (↑u⁻¹ : A) := by
  let a := projectiveLine.pointCoordinates B f 1 (↑u⁻¹ : A)
  let b := projectiveLine.pointCoordinates B f 0 (u : A)
  have h : ∀ n, ∀ z ∈ SymmetricAlgebra.homogeneousSubmodule B (Fin 2 → B) n,
      b z = (u : A) ^ n * a z := by
    intro n z hz
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r => simp [a, b]
    | add x y _ _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | mem_mul x hx _ y _ hy =>
      obtain ⟨v, rfl⟩ := hx
      have hv : b (SymmetricAlgebra.ι B (Fin 2 → B) v) =
          (u : A) * a (SymmetricAlgebra.ι B (Fin 2 → B) v) := by
        rw [projectiveLine.ι_eq_smul_coord_add_smul_coord B (0 : Fin 2)]
        simp only [Algebra.smul_def, map_add, map_mul, a, b,
          projectiveLine.pointCoordinates_algebraMap]
        change f (v 0) * b (projectiveLine.coord B 0) +
          f (v 1) * b (projectiveLine.coord B 1) =
          (u : A) * (f (v 0) * a (projectiveLine.coord B 0) +
            f (v 1) * a (projectiveLine.coord B 1))
        have hzero : a (projectiveLine.coord B 0) = (↑u⁻¹ : A) :=
          projectiveLine.pointCoordinates_coord_rev B f 1 _
        have hone : b (projectiveLine.coord B 1) = (u : A) :=
          projectiveLine.pointCoordinates_coord_rev B f 0 _
        rw [hzero, hone]
        simp only [a, b, projectiveLine.pointCoordinates_coord_self, mul_one, mul_add]
        rw [mul_left_comm (u : A) (f (v 0)), Units.mul_inv, mul_one,
          mul_comm (u : A) (f (v 1))]
      rw [map_mul, map_mul, hv, hy, pow_succ']
      ring
  rw [projectiveLine.polynomialPoint_eq_fromGlobalSections,
    projectiveLine.polynomialPoint_eq_fromGlobalSections]
  let v := u.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom
  have hs (n : ℕ) (z : SymmetricAlgebra B (Fin 2 → B))
      (hz : z ∈ SymmetricAlgebra.homogeneousSubmodule B (Fin 2 → B) n) :
      ((Scheme.ΓSpecIso (.of A)).inv.hom.comp b) z =
      (v : Γ(Spec (.of A), ⊤)) ^ n * ((Scheme.ΓSpecIso (.of A)).inv.hom.comp a) z := by
    simp only [RingHom.comp_apply, h n z hz, map_mul, map_pow, v, Units.coe_map]
    rfl
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling _
    ((Scheme.ΓSpecIso (.of A)).inv.hom.comp a)
    ((Scheme.ΓSpecIso (.of A)).inv.hom.comp b) v hs _

private theorem coeToPowerSeries_flat (R : Type) [CommRing R] [IsNoetherianRing R] :
    (Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧).Flat := by
  let e := MvPolynomial.uniqueAlgEquiv R PUnit
  let S := MvPolynomial PUnit R
  let k : S →+* PowerSeries R := algebraMap S (MvPowerSeries PUnit R)
  have hf : k.Flat := by
    apply RingHom.flat_algebraMap_iff.mpr
    exact Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv PUnit R).toLinearEquiv
  have h :
      (Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧) = k.comp e.symm.toRingHom := by
    apply RingHom.ext
    intro p
    exact Polynomial.pUnitAlgEquiv_symm_toPowerSeries (f := p)
  rw [h]
  exact (RingHom.Flat.of_bijective e.symm.bijective).comp hf

private theorem polynomialCoefficientMap_flat (B R : Type) [CommRing B] [CommRing R]
    [Algebra B R] [Module.Flat B R] : (Polynomial.mapRingHom (algebraMap B R)).Flat := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap B R))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact (Flat.SpecMap_iff (f := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap B R)))).mp
    (MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial B R).flip inferInstance)

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev B := PrimeToLevelRing N
private abbrev D := PuncturedTateDisk R

/-- The formal infinity coordinate on the Tate disk. -/
def tateReciprocalJRingMap : (B N)[X] →+* R⟦X⟧ :=
  ((tateReciprocalJCoordinate R).substAlgEquiv.toRingHom.comp
    Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (algebraMap (B N) R))

private def diskCoefficientMap : B N →+* D R :=
  (algebraMap R⟦X⟧ (D R)).comp (PowerSeries.C.comp (algebraMap (B N) R))

omit [NeZero N] in
private theorem tateReciprocalJRingMap_comp :
    (algebraMap R⟦X⟧ (D R)).comp (tateReciprocalJRingMap N R) =
      Polynomial.eval₂RingHom (diskCoefficientMap N R)
        (algebraMap R⟦X⟧ (D R) ((tateReciprocalJCoordinate R).substAlgEquiv X)) := by
  ext <;> simp [tateReciprocalJRingMap, diskCoefficientMap]
  rfl

/-- The infinity chart of the projective j-line on the whole formal Tate disk. -/
def tateFormalJMap : Spec (.of R⟦X⟧) ⟶ projectiveLine (B N) :=
  Spec.map (CommRingCat.ofHom (tateReciprocalJRingMap N R)) ≫ projectiveLine.polynomialChartι (B N) 1

omit [NeZero N] in
theorem tateFormalJMap_flat [IsNoetherianRing R] [Module.Flat (B N) R] :
    Flat (tateFormalJMap N R) := by
  have hf : RingHom.Flat (R := (B N)[X]) (S := R⟦X⟧) (tateReciprocalJRingMap N R) := by
    unfold tateReciprocalJRingMap
    exact (polynomialCoefficientMap_flat (B N) R).comp ((coeToPowerSeries_flat R).comp
      (RingHom.Flat.of_bijective (f := (tateReciprocalJCoordinate R).substAlgEquiv.toRingHom)
        ((tateReciprocalJCoordinate R).substAlgEquiv.bijective)))
  let φ : CommRingCat.of ((B N)[X]) ⟶ CommRingCat.of R⟦X⟧ :=
    CommRingCat.ofHom (tateReciprocalJRingMap N R)
  have : Flat (Spec.map φ) := (Flat.SpecMap_iff (f := φ)).mpr hf
  exact Flat.comp (Spec.map φ) (projectiveLine.polynomialChartι (B N) 1)

omit [NeZero N] in
private theorem puncturedTateFamily_jMap_eq_polynomial :
    ellipticFamilyJMap N (puncturedTateFamily N R) =
      projectiveLine.polynomialPoint (B N) (diskCoefficientMap N R) 0 (puncturedTateCurve R).j := by
  let E := puncturedTateFamily N R
  let A := CommRingCat.of (D R)
  let a : Spec A ⟶ E.base := 𝟙 _
  have hf : a ≫ E.structureMap = Spec.map (CommRingCat.ofHom (diskCoefficientMap N R)) :=
    Category.id_comp _
  have hj : (Scheme.ΓSpecIso A).hom (a.appTop E.curve.j) = (puncturedTateCurve R).j := by
    change (Scheme.ΓSpecIso A).hom (Scheme.Hom.appTop (𝟙 (Spec A))
      (puncturedTateCurve R).toEllipticCurveGeom.j) = _
    rw [Scheme.Hom.id_appTop, WeierstrassCurve.j_toEllipticCurveGeom]
    change (((Scheme.ΓSpecIso A).inv ≫ (Scheme.ΓSpecIso A).hom)) (puncturedTateCurve R).j = _
    rw [Iso.inv_hom_id]
    rfl
  have he := ellipticFamilyJMap_comp_Spec N E a
  rw [hf, Spec.preimage_map, hj] at he
  change (𝟙 _) ≫ ellipticFamilyJMap N E = _ at he
  rw [Category.id_comp] at he
  exact he

omit [NeZero N] in
/-- The punctured Tate family's actual j-map in the reciprocal chart. -/
theorem puncturedTateFamily_jMap_eq_formal :
    ellipticFamilyJMap N (puncturedTateFamily N R) =
      Spec.map (CommRingCat.ofHom (algebraMap R⟦X⟧ (D R))) ≫ tateFormalJMap N R := by
  rw [puncturedTateFamily_jMap_eq_polynomial]
  obtain ⟨u, hu⟩ := puncturedTateCurve_j_isUnit R
  rw [← hu, polynomialPoint_zero_eq_one_reciprocal]
  have hr : (↑u⁻¹ : D R) = algebraMap R⟦X⟧ (D R)
      ((tateReciprocalJCoordinate R).substAlgEquiv X) := by
    rw [tateReciprocalJCoordinate_subst_X]
    apply (Units.mul_left_inj u).mp
    rw [Units.inv_mul, hu, mul_comm, puncturedTateCurve_j_mul_reciprocal]
  rw [hr, projectiveLine.polynomialPoint_def]
  rw [← tateReciprocalJRingMap_comp N R]
  unfold tateFormalJMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc]

omit [NeZero N] in
theorem puncturedTateFamily_jMap_flat [IsNoetherianRing R] [Module.Flat (B N) R] :
    Flat (ellipticFamilyJMap N (puncturedTateFamily N R)) := by
  rw [puncturedTateFamily_jMap_eq_formal]
  have : Flat (tateFormalJMap N R) := tateFormalJMap_flat N R
  let f := Spec.map (CommRingCat.ofHom (algebraMap R⟦X⟧ (D R)))
  have : Flat f := by
    apply Flat.SpecMap_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact Flat.comp f (tateFormalJMap N R)

/-- For any flat Noetherian arithmetic coefficient ring, the canonical finite
normalization and the actual fine modular open coincide over the punctured Tate disk. -/
theorem puncturedTateModularToCanonical_isIso_of_signComparison [IsNoetherianRing R] [Module.Flat (B N) R]
    (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) : IsIso (puncturedTateModularToCanonical N R) := by
  have : Flat (ellipticFamilyJMap N (puncturedTateFamily N R)) := puncturedTateFamily_jMap_flat N R
  exact puncturedTateModularToCanonical_isIso_of_flat_of_signComparison N R hN hSign

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularToCanonical_isIso [IsNoetherianRing R] [Module.Flat (B N) R]
    (hN : 4 ≤ N) (hEven : 2 ∣ N) : IsIso (puncturedTateModularToCanonical N R) :=
  puncturedTateModularToCanonical_isIso_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

/-- A characteristic-zero domain over the prime-to-level base is flat over that base. -/
theorem primeToLevel_coeff_flat_of_charZero [IsDomain R] [CharZero R] :
    Module.Flat (B N) R := by
  let S := Submonoid.powers (N : ℤ)
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hS : S ≤ nonZeroDivisors ℤ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hn)
  have : IsDedekindDomain (B N) := IsLocalization.isDedekindDomain ℤ hS (B N)
  have hi : Function.Injective (algebraMap (B N) R) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq S (algebraMap (B N) R)).mpr
    intro x y
    constructor
    · exact congrArg (algebraMap (B N) R)
    · intro h
      have he : (algebraMap (B N) R).comp (algebraMap ℤ (B N)) = Int.castRingHom R :=
        Subsingleton.elim _ _
      have hxy : (x : R) = (y : R) := by rwa [← RingHom.comp_apply, ← RingHom.comp_apply, he] at h
      exact congrArg (algebraMap ℤ (B N)) (Int.cast_injective hxy)
  have : Module.IsTorsionFree (B N) R := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  infer_instance

/-- The canonical punctured comparison over any Noetherian domain of characteristic
zero, including a mixed-characteristic discrete valuation ring at three. -/
theorem puncturedTateModularToCanonical_isIso_of_charZero_of_signComparison [IsDomain R] [CharZero R]
    [IsNoetherianRing R] (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    IsIso (puncturedTateModularToCanonical N R) :=
  let := primeToLevel_coeff_flat_of_charZero N R
  puncturedTateModularToCanonical_isIso_of_signComparison N R hN hSign

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularToCanonical_isIso_of_charZero [IsDomain R] [CharZero R]
    [IsNoetherianRing R] (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    IsIso (puncturedTateModularToCanonical N R) :=
  puncturedTateModularToCanonical_isIso_of_charZero_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

private instance puncturedCanonicalAtThree_neZero (k : ℕ) : NeZero (primeThreeLevel k) :=
  ⟨Nat.ne_of_gt ((by decide : 0 < 4).trans_le (four_le_primeThreeLevel k))⟩

/-- The paper's levels (37 \cdot 2^{k+1}) on the whole punctured disk, over any
Noetherian characteristic-zero domain admitting the level-invertible base map. -/
theorem puncturedTateModularToCanonical_isIso_atThree (k : ℕ) (S : Type) [CommRing S]
    [IsDomain S] [CharZero S] [IsNoetherianRing S] [Algebra (PrimeToLevelRing (primeThreeLevel k)) S] :
    IsIso (puncturedTateModularToCanonical (primeThreeLevel k) S) := by
  refine puncturedTateModularToCanonical_isIso_of_charZero _ _ (four_le_primeThreeLevel k) ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 37

#print axioms primeToLevel_coeff_flat_of_charZero
#print axioms puncturedTateModularToCanonical_isIso_atThree
#print axioms puncturedTateModularToCanonical_isIso_of_charZero
#print axioms puncturedTateModularToCanonical_isIso_of_charZero_of_signComparison
#print axioms puncturedTateFamily_jMap_eq_formal
#print axioms puncturedTateFamily_jMap_flat
#print axioms puncturedTateModularToCanonical_isIso
#print axioms puncturedTateModularToCanonical_isIso_of_signComparison
#print axioms tateFormalJMap_flat

end
end NajmanSupersingular.YOneModel
