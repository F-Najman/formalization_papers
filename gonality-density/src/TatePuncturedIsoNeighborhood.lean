import TatePuncturedLocalIsoAtThree
import ModularJLineQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.RingTheory.Localization.Isomorphism

/-!
# Zariski comparison neighborhoods at the prime three
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

private theorem isIso_localizedMap_iff_pullback {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (f : A →+* B) (M : Submonoid A) [Algebra A A'] [Algebra B B']
    [IsLocalization M A'] [IsLocalization (M.map f) B'] (g : A' →+* B')
    (hg : g.comp (algebraMap A A') = (algebraMap B B').comp f) :
    IsIso (pullback.snd (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom (algebraMap A A')))) ↔
      Function.Bijective g := by
  have H := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization f g hg M)
  change IsPullback
    (Spec.map (CommRingCat.ofHom (algebraMap B B'))) (Spec.map (CommRingCat.ofHom g))
    (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom (algebraMap A A'))) at H
  rw [← isIso_comp_left_iff H.isoPullback.hom (pullback.snd _ _), H.isoPullback_hom_snd,
    isIso_SpecMap_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pullback_snd_iff_of_affine_chart {X Y : Scheme.{u}} {A B C : CommRingCat.{u}}
    (f : X ⟶ Y) (φ : A ⟶ B)
    (ex : X ≅ Spec B) (ey : Y ≅ Spec A)
    (h : f ≫ ey.hom = ex.hom ≫ Spec.map φ) (b : Spec C ⟶ Spec A) :
    IsIso (pullback.snd f (b ≫ ey.inv)) ↔ IsIso (pullback.snd (Spec.map φ) b) := by
  let m := pullback.map f (b ≫ ey.inv) (Spec.map φ) b ex.hom (𝟙 _) ey.hom h (by simp)
  have : IsIso m := inferInstance
  have hm : m ≫ pullback.snd (Spec.map φ) b = pullback.snd f (b ≫ ey.inv) := by simp [m]
  rw [← hm, isIso_comp_left_iff]

private theorem residue_three_at_prime {A : CommRingCat.{u}} (p : Spec A)
    (h : (3 : (Spec A).residueField p) = 0) :
    letI := p.isPrime
    residue (Localization.AtPrime p.asIdeal) 3 = 0 := by
  have := p.isPrime
  have h' : (3 : p.asIdeal.ResidueField) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (Scheme.Spec.residueFieldIso A p).hom h
  have hm : (3 : A) ∈ p.asIdeal := Ideal.algebraMap_residueField_eq_zero.mp
    (by simpa only [map_ofNat] using h')
  apply (residue_eq_zero_iff _).2
  rw [← map_ofNat (algebraMap A (Localization.AtPrime p.asIdeal)) 3]
  change (3 : A) ∈ (maximalIdeal (Localization.AtPrime p.asIdeal)).under A
  rwa [Localization.AtPrime.under_maximalIdeal]

private theorem exists_openNeighborhood_isIso_pullback_of_local_test
    {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) [IsFinite f]
    [LocallyOfFinitePresentation f] (y : Y)
    (h : ∀ (A : CommRingCat.{u}) (ey : Y ≅ Spec A),
      let p := ey.hom y
      letI := p.isPrime
      IsIso (pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.AtPrime p.asIdeal))) ≫ ey.inv))) :
    ∃ (U : Scheme.{u}) (i : U ⟶ Y),
      IsOpenImmersion i ∧ y ∈ Set.range i ∧ IsIso (pullback.snd f i) := by
  let A := Γ(Y, ⊤)
  let ey := Y.isoSpec
  have : IsFinite (f ≫ ey.hom) := inferInstance
  have : LocallyOfFinitePresentation (f ≫ ey.hom) := inferInstance
  obtain ⟨B, φ, ex, hφ, _, _⟩ := (f ≫ ey.hom).exists_iso_Spec_of_isFinite
  have hfSpec : LocallyOfFinitePresentation (Spec.map φ) := by
    have := (show LocallyOfFinitePresentation (f ≫ ey.hom) from inferInstance)
    rw [← hφ] at this
    exact (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      ex.hom (Spec.map φ)).mp this
  have hfp := (LocallyOfFinitePresentation.SpecMap_iff φ).mp hfSpec
  let p := ey.hom y
  have hp := p.isPrime
  let P := p.asIdeal.primeCompl
  let b := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime p.asIdeal)))
  let g := IsLocalization.map (S := Localization P) (Localization (P.map φ.hom))
    φ.hom (Submonoid.le_comap_map P)
  have hg : Function.Bijective g := by
    apply (isIso_localizedMap_iff_pullback φ.hom P g (IsLocalization.map_comp _)).mp
    exact (isIso_pullback_snd_iff_of_affine_chart f φ ex ey hφ.symm b).mp
      (h A ey)
  obtain ⟨r, hr, hrIso⟩ := φ.hom.exists_bijective_localizationAway_of_finitePresentation hfp P hg
  let c := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  refine ⟨_, c ≫ ey.inv, inferInstance, ?_, ?_⟩
  · have hmem : p ∈ c.opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway]
      exact hr
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz]
    exact congrArg (fun z : Y ⟶ Y ↦ z y) ey.hom_inv_id
  · apply (isIso_pullback_snd_iff_of_affine_chart f φ ex ey hφ.symm c).mpr
    have : IsLocalization ((Submonoid.powers r).map φ.hom)
        (Localization.Away (φ.hom r)) := by
      rw [Submonoid.map_powers]
      infer_instance
    apply (isIso_localizedMap_iff_pullback φ.hom (Submonoid.powers r)
      (Localization.awayMap φ.hom r) ?_).mpr hrIso
    exact IsLocalization.map_comp _

/-- A finite, locally finitely presented morphism of affine schemes which is an isomorphism
on local tests at three is an isomorphism on a Zariski neighborhood of each such point. -/
theorem exists_openNeighborhood_isIso_pullback_at_three {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [IsFinite f] [LocallyOfFinitePresentation f]
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A],
      residue A (3 : A) = 0 → ∀ a : Spec (.of A) ⟶ Y, IsIso (pullback.snd f a))
    (y : Y) (hy : (3 : Y.residueField y) = 0) :
    ∃ (U : Scheme.{u}) (i : U ⟶ Y),
      IsOpenImmersion i ∧ y ∈ Set.range i ∧ IsIso (pullback.snd f i) := by
  refine exists_openNeighborhood_isIso_pullback_of_local_test f y fun A ey ↦ ?_
  let p := ey.hom y
  have hp3 : (3 : (Spec A).residueField p) = 0 := by
    have he := (ey.hom.residueFieldMap y).hom.injective
    apply he
    simp only [map_ofNat, map_zero]
    exact hy
  have := p.isPrime
  exact h _ (residue_three_at_prime p hp3) _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_morphismRestrict_to_opensRange_of_isIso_pullback {X Y T : Scheme.{u}}
    (f : X ⟶ Y) (i : T ⟶ Y) [IsOpenImmersion i]
    (h : IsIso (pullback.snd f i)) : IsIso (f ∣_ i.opensRange) := by
  let e := i.isoOpensRange
  let j := i.opensRange.ι
  let m := pullback.map f i f j (𝟙 X) e.hom (𝟙 Y) (by simp)
    (by simpa only [Category.comp_id] using (Scheme.Hom.isoOpensRange_hom_ι i).symm)
  have : IsIso m := inferInstance
  have hm : m ≫ pullback.snd f j = pullback.snd f i ≫ e.hom := by simp [m]
  have : IsIso (pullback.snd f j) := by
    rw [← isIso_comp_left_iff m (pullback.snd f j), hm]
    infer_instance
  unfold morphismRestrict
  infer_instance

/-- A finite, finitely presented morphism over an affine base is an isomorphism when
its pullback to every local ring is an isomorphism. -/
theorem isIso_of_finite_of_locallyOfFinitePresentation_of_all_local_tests
    {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) [IsFinite f] [LocallyOfFinitePresentation f]
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A],
      ∀ a : Spec (.of A) ⟶ Y, IsIso (pullback.snd f a)) : IsIso f := by
  apply (Scheme.Hom.isoLocus_eq_top_iff f).mp
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨U, i, hi, hy, hiso⟩ := exists_openNeighborhood_isIso_pullback_of_local_test f y (by
    intro A e
    dsimp only
    have := (e.hom y).isPrime
    exact h (Localization.AtPrime (e.hom y).asIdeal) _)
  exact (f.mem_isoLocus_iff).mpr ⟨i.opensRange, hy,
    isIso_morphismRestrict_to_opensRange_of_isIso_pullback f i hiso⟩

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev E := puncturedTateFamily N R

private abbrev T := pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))

/-- The punctured sign comparison is locally of finite presentation. -/
theorem puncturedTateSignQuotient_comparison_finitePresentation (hN : 4 ≤ N) :
    LocallyOfFinitePresentation (naiveLevelSignQuotientToModularPullback N (puncturedTateFamily N R) hN) := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  let g : T N R ⟶ (E N R).base := pullback.snd _ _
  have : Etale (f ≫ g) := (puncturedTateSignQuotient_finite_etale N hN R).2
  have := smoothOfRelativeDimension_one_levelInvertBase N hN
  have : Smooth (levelStructure N (levelInvertBase N)) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (primeToLevelModularJMap N ≫
      (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)) := by
    rw [primeToLevelModularJMap_comp]
    infer_instance
  have : LocallyOfFiniteType (primeToLevelModularJMap N) := locallyOfFiniteType_of_comp _
    (projectiveLine (PrimeToLevelRing N) ↘ levelInvertBase N)
  have : LocallyOfFiniteType g := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd (primeToLevelModularJMap N)
      (ellipticFamilyJMap N (E N R))))
  exact locallyOfFinitePresentation_of_comp f g

/-- The actual sign-quotient comparison is an isomorphism on the single open given by
its isomorphism locus, which contains every point of the actual modular pullback with residue
characteristic three. This holds over the mixed-characteristic coefficients themselves. -/
theorem puncturedTateSignQuotient_comparison_isoLocus_at_three (hN : 4 ≤ N)
    (y : T N R) (hy : (3 : (T N R).residueField y) = 0) :
    y ∈ (naiveLevelSignQuotientToModularPullback N (E N R) hN).isoLocus := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  let g : T N R ⟶ (E N R).base := pullback.snd _ _
  have : IsAffine (E N R).base := inferInstanceAs (IsAffine (Spec (.of (PuncturedTateDisk R))))
  have : IsAffineHom g := inferInstance
  have : IsAffine (T N R) := isAffine_of_isAffineHom g
  have : IsFinite f := puncturedTateSignQuotient_comparison_finite N R hN
  have : LocallyOfFinitePresentation f :=
    puncturedTateSignQuotient_comparison_finitePresentation N R hN
  obtain ⟨U, i, hi, hiy, hiso⟩ := exists_openNeighborhood_isIso_pullback_at_three f
    (fun A _ _ hc s ↦ puncturedTateSignQuotient_comparison_localIso_at_three N R hN
      (A := A) hc s) y hy
  exact (f.mem_isoLocus_iff).mpr ⟨i.opensRange, hiy,
    isIso_morphismRestrict_to_opensRange_of_isIso_pullback f i hiso⟩

/-- With characteristic-three coefficients, the punctured Tate comparison is an
isomorphism of schemes over the entire punctured disk. -/
theorem puncturedTateSignQuotient_comparison_iso_in_characteristic_three (hN : 4 ≤ N)
    (h3 : (3 : R) = 0) : IsIso (naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  let g : T N R ⟶ (E N R).base := pullback.snd _ _
  change IsIso f
  apply (Scheme.Hom.isoLocus_eq_top_iff f).mp
  apply eq_top_iff.mpr
  intro y _
  apply puncturedTateSignQuotient_comparison_isoLocus_at_three N R hN
  let B := PuncturedTateDisk R
  let p : Spec (.of B) := g y
  have hB : (3 : B) = 0 := by
    let a := (algebraMap (PowerSeries R) B).comp PowerSeries.C
    simpa only [map_ofNat, map_zero] using congrArg a h3
  have := p.isPrime
  have hp : (3 : p.asIdeal.ResidueField) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap B p.asIdeal.ResidueField) hB
  have hgp : (3 : (E N R).base.residueField (g y)) = 0 := by
    change (3 : (Spec (.of B)).residueField p) = 0
    simpa only [map_ofNat, map_zero] using congrArg (Scheme.Spec.residueFieldIso (.of B) p).inv hp
  simpa only [map_ofNat, map_zero] using congrArg (g.residueFieldMap y) hgp

/-- The sign quotient of the exact-order cover of the Tate curve is the actual
modular pullback over the full punctured Tate disk when two is invertible. The
coefficient ring may have mixed characteristic. -/
theorem puncturedTateSignQuotient_comparison_iso_of_two_isUnit
    (hN : 4 ≤ N) (h2 : IsUnit (2 : R)) :
    IsIso (naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  let g : T N R ⟶ (E N R).base := pullback.snd _ _
  have : IsAffine (E N R).base := inferInstanceAs (IsAffine (Spec (.of (PuncturedTateDisk R))))
  have : IsAffineHom g := inferInstance
  have : IsAffine (T N R) := isAffine_of_isAffineHom g
  have : IsFinite f := puncturedTateSignQuotient_comparison_finite N R hN
  have : LocallyOfFinitePresentation f :=
    puncturedTateSignQuotient_comparison_finitePresentation N R hN
  refine isIso_of_finite_of_locallyOfFinitePresentation_of_all_local_tests f ?_
  intro A _ _ a
  refine isIso_pullback_of_strictHenselianLocalIso f ?_ a
  intro B _ _ b
  exact finite_isIso_pullback_of_strictHenselian_test f
    (fun C _ _ ↦ puncturedTateSignQuotient_comparison_bijective_of_two_isUnit N R hN h2
      (A := C)) b

/-- At even level the unit hypothesis holds over every prime-to-level algebra. -/
theorem puncturedTateSignQuotient_comparison_iso_of_even_level (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    IsIso (naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  refine puncturedTateSignQuotient_comparison_iso_of_two_isUnit N R hN ?_
  have h : IsUnit (N : PrimeToLevelRing N) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := PrimeToLevelRing N) (N : ℤ))
  have hR : IsUnit (N : R) := by
    simpa only [map_natCast] using h.map (algebraMap (PrimeToLevelRing N) R)
  obtain ⟨m, hm⟩ := hEven
  have h' : IsUnit ((2 : R) * (m : R)) := by
    simpa only [hm, Nat.cast_mul, Nat.cast_ofNat] using hR
  exact ((Commute.all (2 : R) (m : R)).isUnit_mul_iff.mp h').1

/-- The sign quotient of the primitive Tate markings agrees with the actual modular
pullback over every coefficient algebra of the prime-to-level base. -/
def HasPuncturedSignComparison : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R] (hN : 4 ≤ N),
    IsIso (naiveLevelSignQuotientToModularPullback N (puncturedTateFamily N R) hN)

/-- At even level the punctured comparison holds over every coefficient algebra. -/
theorem hasPuncturedSignComparison_of_even_level (hEven : 2 ∣ N) : HasPuncturedSignComparison N :=
  fun R _ _ hN ↦ puncturedTateSignQuotient_comparison_iso_of_even_level N R hN hEven

/-- The actual modular pullback over the punctured Tate disk is finite étale when the
punctured sign comparison holds. -/
theorem puncturedTateModularPullback_finite_etale_of_signComparison (hN : 4 ≤ N) (hSign : HasPuncturedSignComparison N) :
    IsFinite (pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) ∧
      Etale (pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  let g := pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))
  have : IsIso f := hSign R hN
  have ⟨hf, he⟩ := puncturedTateSignQuotient_finite_etale N hN R
  exact ⟨(MorphismProperty.cancel_left_of_respectsIso @IsFinite f g).mp hf,
    (MorphismProperty.cancel_left_of_respectsIso @Etale f g).mp he⟩

/-- The even-level form of the punctured sign comparison result. -/
theorem puncturedTateModularPullback_finite_etale_of_even_level (hN : 4 ≤ N) (hEven : 2 ∣ N) :
    IsFinite (pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) ∧
      Etale (pullback.snd (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) :=
  puncturedTateModularPullback_finite_etale_of_signComparison N R hN (hasPuncturedSignComparison_of_even_level N hEven)

#print axioms hasPuncturedSignComparison_of_even_level
#print axioms puncturedTateModularPullback_finite_etale_of_even_level
#print axioms puncturedTateModularPullback_finite_etale_of_signComparison
#print axioms puncturedTateSignQuotient_comparison_iso_of_even_level
#print axioms puncturedTateSignQuotient_comparison_iso_of_two_isUnit
#print axioms isIso_of_finite_of_locallyOfFinitePresentation_of_all_local_tests
#print axioms puncturedTateSignQuotient_comparison_iso_in_characteristic_three
#print axioms puncturedTateSignQuotient_comparison_isoLocus_at_three
#print axioms exists_openNeighborhood_isIso_pullback_at_three

end
end NajmanSupersingular.YOneModel
