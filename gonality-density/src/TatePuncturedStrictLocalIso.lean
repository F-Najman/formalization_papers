import TatePuncturedComparisonAtThree
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.RingTheory.Henselian.FiniteDecomposition

/-!
# The punctured modular comparison over strictly henselian neighborhoods
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

private theorem finiteLocal_residue_three {A C : Type u} [CommRing A] [CommRing C]
    [IsLocalRing A] [IsLocalRing C] [Algebra A C] [Module.Finite A C]
    (h3 : residue A (3 : A) = 0) : residue C (3 : C) = 0 := by
  have hm : ((maximalIdeal C).comap (algebraMap A C)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (algebraMap_isIntegral_iff.mpr inferInstance) _
  have he := IsLocalRing.eq_maximalIdeal hm
  have hx : (3 : A) ∈ (maximalIdeal C).comap (algebraMap A C) := by
    rw [he, ← IsLocalRing.residue_eq_zero_iff]
    exact h3
  exact (IsLocalRing.residue_eq_zero_iff _).2 (by simpa only [Ideal.mem_comap, map_ofNat] using hx)

private theorem spec_factor_hom_ext {B : Type u} [CommRing B] {ι : Type u}
    {C : ι → Type u} [∀ i, CommRing (C i)] (e : B ≃+* ∀ i, C i)
    (f g : Spec (.of B) ⟶ Spec (.of B))
    (h : ∀ i, Spec.map (CommRingCat.ofHom ((Pi.evalRingHom C i).comp e.toRingHom)) ≫ f =
      Spec.map (CommRingCat.ofHom ((Pi.evalRingHom C i).comp e.toRingHom)) ≫ g) : f = g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext b
  apply e.injective
  funext i
  have hi := h i
  rw [← Spec.map_comp, ← Spec.map_comp] at hi
  exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of (C i) ↦ k b) (Spec.map_injective hi)

private theorem finiteBaseChange_hom_ext {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (a : Spec (.of A) ⟶ Y)
    (s t : pullback f a ⟶ pullback f a)
    (h : ∀ (C : Type u) [CommRing C] [IsStrictlyHenselianLocalRing C]
      [Algebra A C] [Module.Finite A C],
      ∀ i : Spec (.of C) ⟶ pullback f a, i ≫ s = i ≫ t) :
    s = t := by
  obtain ⟨B, φ, e, _, hφ, _⟩ := f.exists_iso_Spec_pullback_of_isFinite a
  let B' := (B : Type u)
  let : Algebra A B' := φ.hom.toAlgebra
  have : Module.Finite A B' := RingHom.finite_algebraMap.mp hφ
  obtain ⟨ι, _, J, hJ, ⟨F⟩⟩ :=
    HenselianLocalRing.exists_algEquiv_pi_strictlyHenselianLocalRing (R := A) B'
  let C (i : ι) := B' ⧸ J i
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  refine spec_factor_hom_ext (C := C) F.toRingEquiv _ _ fun i ↦ ?_
  have : IsStrictlyHenselianLocalRing (C i) := hJ i
  have : Module.Finite A (C i) := .of_surjective
    (Ideal.Quotient.mkₐ A (J i)).toLinearMap (Ideal.Quotient.mk_surjective (I := J i))
  let v := Spec.map (CommRingCat.ofHom ((Pi.evalRingHom C i).comp F.toRingEquiv.toRingHom))
  have hi := h (C i) (v ≫ e.inv)
  simpa only [Category.assoc] using congrArg (· ≫ e.hom) hi

private theorem finite_isIso_pullback_of_strictHenselian_test_for_finite_algebras
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    (h : ∀ (C : Type u) [CommRing C] [IsStrictlyHenselianLocalRing C]
      [Algebra A C] [Module.Finite A C],
      Function.Bijective (fun t : Spec (.of C) ⟶ X ↦ t ≫ f))
    (a : Spec (.of A) ⟶ Y) : IsIso (pullback.snd f a) := by
  obtain ⟨b, hb⟩ := (h A).surjective a
  let p := pullback.snd f a
  let s : Spec (.of A) ⟶ pullback f a := pullback.lift b (𝟙 _) (by simpa using hb)
  have hs : s ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hp : p ≫ s = 𝟙 _ := by
    refine finiteBaseChange_hom_ext f a _ _ fun C _ _ _ _ i ↦ ?_
    have pC : (i ≫ (p ≫ s)) ≫ p = (i ≫ 𝟙 _) ≫ p := by simp [Category.assoc, hs, p]
    refine pullback.hom_ext ?_ pC
    apply (h C).injective
    simp only [Category.assoc]
    rw [pullback.condition]
    simpa only [Category.assoc] using congrArg (· ≫ a) pC
  exact ⟨s, hp, hs⟩

/-- A finite morphism bijective on strict henselian tests becomes an isomorphism after
base change along each such test. -/
theorem finite_isIso_pullback_of_strictHenselian_test {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f]
    (h : ∀ (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A],
      Function.Bijective (fun t : Spec (.of A) ⟶ X ↦ t ≫ f))
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    (a : Spec (.of A) ⟶ Y) : IsIso (pullback.snd f a) :=
  finite_isIso_pullback_of_strictHenselian_test_for_finite_algebras f
    (fun C _ _ _ _ ↦ h C) a

/-- Finite strictly henselian local extensions preserve residue characteristic three. -/
theorem finite_isIso_pullback_of_strictHenselian_test_at_three {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f]
    (h : ∀ (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A],
      residue A (3 : A) = 0 →
        Function.Bijective (fun t : Spec (.of A) ⟶ X ↦ t ≫ f))
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    (h3 : residue A (3 : A) = 0) (a : Spec (.of A) ⟶ Y) :
    IsIso (pullback.snd f a) :=
  finite_isIso_pullback_of_strictHenselian_test_for_finite_algebras f
    (fun C _ _ _ _ ↦ h C (finiteLocal_residue_three (C := C) h3)) a

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev E := puncturedTateFamily N R

/-- The actual comparison morphism from the sign quotient to the modular pullback is finite. -/
theorem puncturedTateSignQuotient_comparison_finite (hN : 4 ≤ N) :
    IsFinite (naiveLevelSignQuotientToModularPullback N (E N R) hN) := by
  have hf := (puncturedTateSignQuotient_finite_etale N hN R).1
  have : IsAffineHom (primeToLevelModularJMap N) := inferInstance
  exact IsFinite.of_comp _ (pullback.snd (primeToLevelModularJMap N)
    (ellipticFamilyJMap N (E N R)))

/-- The actual comparison morphism is an isomorphism after base change along any strictly
henselian local test at three, as a morphism of schemes over the test ring. -/
theorem puncturedTateSignQuotient_comparison_strictLocalIso_at_three (hN : 4 ≤ N)
    {A : Type} [CommRing A] [IsStrictlyHenselianLocalRing A] (h3 : residue A (3 : A) = 0)
    (a : Spec (.of A) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) :
    IsIso (pullback.snd (naiveLevelSignQuotientToModularPullback N (E N R) hN) a) := by
  let f := naiveLevelSignQuotientToModularPullback N (E N R) hN
  have : IsFinite f := puncturedTateSignQuotient_comparison_finite N R hN
  exact finite_isIso_pullback_of_strictHenselian_test_at_three f
    (fun B _ _ hb ↦ puncturedTateSignQuotient_comparison_bijective_at_three N R hN (A := B) hb)
    h3 a

#print axioms finite_isIso_pullback_of_strictHenselian_test
#print axioms finite_isIso_pullback_of_strictHenselian_test_at_three
#print axioms puncturedTateSignQuotient_comparison_finite
#print axioms puncturedTateSignQuotient_comparison_strictLocalIso_at_three

end
end NajmanSupersingular.YOneModel
