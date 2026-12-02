import DensityMordellLangQuotientRound4FiberEtaleAlgebra
import Mathlib.RingTheory.RingHom.Etale

/-!
# Flatness and unramifiedness from a square of closed-fibre stalks
-/

open IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

private def ringEquivQuotientOfSurjective {A A₀ : Type u} [CommRing A] [CommRing A₀]
    (q : A →+* A₀) (hs : Function.Surjective q) (I : Ideal A) (hI : RingHom.ker q = I) :
    A ⧸ I ≃+* A₀ :=
  (Ideal.quotientEquivAlgOfEq A hI.symm).toRingEquiv.trans (q.quotientKerEquivOfSurjective hs)

private theorem ringEquivQuotientOfSurjective_mk {A A₀ : Type u} [CommRing A] [CommRing A₀]
    (q : A →+* A₀) (hs : Function.Surjective q) (I : Ideal A) (hI : RingHom.ker q = I) (a : A) :
    ringEquivQuotientOfSurjective q hs I hI (Ideal.Quotient.mk I a) = q a := by
  simp [ringEquivQuotientOfSurjective]

set_option backward.isDefEq.respectTransparency false in
/-- A commutative square of local rings where the vertical maps are the
quotients by one base maximal ideal detects flatness and unramifiedness. -/
theorem flat_formallyUnramified_of_closedFibreSquare
    {R A B A₀ B₀ : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing A₀] [CommRing B₀]
    [IsLocalRing R] [IsLocalRing A] [IsLocalRing B] [IsLocalRing A₀] [IsLocalRing B₀]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap A B)] [Module.Flat R B]
    [Algebra.EssFiniteType A B] [Algebra.IsSeparable (ResidueField A) (ResidueField B)]
    (qA : A →+* A₀) (qB : B →+* B₀) (g : A₀ →+* B₀)
    (hA : Function.Surjective qA) (hB : Function.Surjective qB)
    (hAk : RingHom.ker qA = (maximalIdeal R).map (algebraMap R A))
    (hBk : RingHom.ker qB = (maximalIdeal R).map (algebraMap R B))
    (hcomm : g.comp qA = qB.comp (algebraMap A B))
    (hFlat : g.Flat) (hUnr : g.FormallyUnramified) :
    Module.Flat A B ∧ Algebra.FormallyUnramified A B := by
  let I := (maximalIdeal R).map (algebraMap R A)
  let J := I.map (algebraMap A B)
  have hBk' : RingHom.ker qB = J := by
    change _ = ((maximalIdeal R).map (algebraMap R A)).map (algebraMap A B)
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
  let eA := ringEquivQuotientOfSurjective qA hA I hAk
  let eB := ringEquivQuotientOfSurjective qB hB J hBk'
  have hg : algebraMap (A ⧸ I) (B ⧸ J) = eB.symm.toRingHom.comp (g.comp eA.toRingHom) := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply eB.injective
    change eB (Ideal.Quotient.mk J (algebraMap A B a)) = eB (eB.symm (g (eA (Ideal.Quotient.mk I a))))
    rw [eB.apply_symm_apply, ringEquivQuotientOfSurjective_mk, ringEquivQuotientOfSurjective_mk]
    exact (DFunLike.congr_fun hcomm a).symm
  have : Module.Flat (A ⧸ I) (B ⧸ J) := by
    apply RingHom.flat_algebraMap_iff.mp
    rw [hg]
    exact RingHom.Flat.respectsIso.1 _ eB.symm (RingHom.Flat.respectsIso.2 g eA hFlat)
  have : Algebra.FormallyUnramified (A ⧸ I) (B ⧸ J) := by
    apply RingHom.formallyUnramified_algebraMap.mp
    rw [hg]
    exact RingHom.FormallyUnramified.respectsIso.1 _ eB.symm
      (RingHom.FormallyUnramified.respectsIso.2 g eA hUnr)
  have : Nontrivial (A ⧸ I) := eA.symm.injective.nontrivial
  have : Nontrivial (B ⧸ J) := eB.symm.injective.nontrivial
  have : IsLocalRing (A ⧸ I) := .of_surjective' eA.symm.toRingHom eA.symm.surjective
  have : IsLocalRing (B ⧸ J) := .of_surjective' eB.symm.toRingHom eB.symm.surjective
  exact ⟨moduleFlat_of_flat_closedFibre (R := R),
    formallyUnramified_of_formallyUnramified_quotient_map I⟩

#print axioms flat_formallyUnramified_of_closedFibreSquare

end
end GonalityDensity
