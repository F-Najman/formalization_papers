import TatePuncturedStrictLocalIso
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# The punctured modular comparison over local rings at three
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing MorphismProperty
open TauCeti TauCeti.AlgebraicGeometry

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pullback_of_strictHenselianLocalIso_algebra
    {X Y : Scheme.{u}} (f : X ⟶ Y) {A : Type u} [CommRing A] [IsLocalRing A]
    (h : ∀ (S : Type u) [CommRing S] [IsStrictlyHenselianLocalRing S] [Algebra A S]
      [IsLocalHom (algebraMap A S)], ∀ b : Spec (.of S) ⟶ Y, IsIso (pullback.snd f b))
    (a : Spec (.of A) ⟶ Y) : IsIso (pullback.snd f a) := by
  let k := ResidueField A
  let Ω := SeparableClosure k
  let : Algebra A Ω := ((algebraMap k Ω).comp (residue A)).toAlgebra
  have : IsScalarTower A k Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap A Ω) :=
    inferInstanceAs (IsLocalHom ((algebraMap k Ω).comp (residue A)))
  let S : Type u := TauCeti.StrictHenselization.algebra A Ω
  have : IsStrictlyHenselianLocalRing S :=
    TauCeti.StrictHenselization.isStrictlyHenselianLocalRing_algebra (R := A) (Ω := Ω)
  have : IsLocalHom (algebraMap A S) :=
    TauCeti.StrictHenselization.isLocalHom_algebraMap A Ω
  have : Algebra.IndEtale A S := inferInstance
  have : Module.Flat A S := Algebra.IndEtale.flat
  have : Module.FaithfullyFlat A S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let u := Spec.map (CommRingCat.ofHom (algebraMap A S))
  have hu : Flat u ∧ Surjective u :=
    (flat_and_surjective_SpecMap_iff _).2 (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : QuasiCompact u := inferInstanceAs (QuasiCompact (Spec.map _))
  let g := pullback.snd f a
  have : IsIso (pullback.snd f (u ≫ a)) := h S (u ≫ a)
  have H : IsPullback (pullback.fst g u ≫ pullback.fst f a) (pullback.snd g u) f (u ≫ a) :=
    (IsPullback.of_hasPullback g u).paste_horiz (IsPullback.of_hasPullback f a)
  have hp : IsIso (pullback.snd g u) := by
    rw [← H.isoPullback_hom_snd]
    infer_instance
  exact (MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := isomorphisms Scheme.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := g) (g := u) ⟨⟨hu.2, hu.1⟩, inferInstance⟩ hp : IsIso g)

/-- Isomorphisms over strict henselian local tests descend fpqc to local tests. -/
theorem isIso_pullback_of_strictHenselianLocalIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A],
      ∀ a : Spec (.of A) ⟶ Y, IsIso (pullback.snd f a))
    {A : Type u} [CommRing A] [IsLocalRing A]
    (a : Spec (.of A) ⟶ Y) : IsIso (pullback.snd f a) :=
  isIso_pullback_of_strictHenselianLocalIso_algebra f (fun S _ _ _ _ ↦ h S) a

/-- A morphism that becomes an isomorphism after pullback to every strict henselian test
at three is already an isomorphism after pullback to any such local test. -/
theorem isIso_pullback_of_strictHenselianLocalIso_at_three {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A],
      residue A (3 : A) = 0 → ∀ a : Spec (.of A) ⟶ Y, IsIso (pullback.snd f a))
    {A : Type u} [CommRing A] [IsLocalRing A] (h3 : residue A (3 : A) = 0)
    (a : Spec (.of A) ⟶ Y) : IsIso (pullback.snd f a) := by
  refine isIso_pullback_of_strictHenselianLocalIso_algebra f (fun S _ _ _ _ ↦ h S ?_) a
  rw [← map_ofNat (algebraMap A S) 3, residue_eq_zero_iff]
  exact map_nonunit (algebraMap A S) 3 ((residue_eq_zero_iff _).mp h3)

variable (N : ℕ) [NeZero N]
variable (R : Type) [CommRing R] [Algebra (PrimeToLevelRing N) R]

private abbrev E := puncturedTateFamily N R

/-- The actual punctured Tate comparison is an isomorphism after pullback to every local
ring of residue characteristic three, including mixed-characteristic local rings. -/
theorem puncturedTateSignQuotient_comparison_localIso_at_three (hN : 4 ≤ N)
    {A : Type} [CommRing A] [IsLocalRing A] (h3 : residue A (3 : A) = 0)
    (a : Spec (.of A) ⟶ pullback (primeToLevelModularJMap N) (ellipticFamilyJMap N (E N R))) :
    IsIso (pullback.snd (naiveLevelSignQuotientToModularPullback N (E N R) hN) a) :=
  isIso_pullback_of_strictHenselianLocalIso_at_three _
    (fun A _ _ h b ↦ puncturedTateSignQuotient_comparison_strictLocalIso_at_three N R hN (A := A) h b)
    h3 a

#print axioms isIso_pullback_of_strictHenselianLocalIso
#print axioms isIso_pullback_of_strictHenselianLocalIso_at_three
#print axioms puncturedTateSignQuotient_comparison_localIso_at_three

end
end NajmanSupersingular.YOneModel
