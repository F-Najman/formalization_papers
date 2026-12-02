import DensityMordellLangBoundedGenericSeparator
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Module

namespace GonalityDensity

/-- Injectivity on geometric points implies that distinct maximal residues
have distinct minimal polynomials of the separating element. -/
theorem residue_minpoly_injective_of_geometric_separator {K A L : Type*}
    [Field K] [Field L] [IsAlgClosed L] [Algebra K L] [CommRing A] [Algebra K A]
    [Module.Finite K A] (t : A)
    (ht : Function.Injective (fun f : A →ₐ[K] L ↦ f t)) :
    Function.Injective (fun p : MaximalSpectrum A ↦ minpoly K (Ideal.Quotient.mk p.asIdeal t)) := by
  intro p q hpq
  let E := A ⧸ p.asIdeal
  let F := A ⧸ q.asIdeal
  letI : Field E := Ideal.Quotient.field p.asIdeal
  letI : Field F := Ideal.Quotient.field q.asIdeal
  let x : E := Ideal.Quotient.mk p.asIdeal t
  let y : F := Ideal.Quotient.mk q.asIdeal t
  let f : E →ₐ[K] L := IsAlgClosed.lift
  let m := minpoly K y
  change minpoly K x = m at hpq
  have hm : Fact (Irreducible m) :=
    ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) y)⟩
  letI : Fact (Irreducible m) := hm
  let R := AdjoinRoot m
  let b : R →ₐ[K] F := AdjoinRoot.liftAlgHom m (Algebra.ofId K F) y
    (minpoly.aeval K y)
  let a : R →ₐ[K] L := AdjoinRoot.liftAlgHom m (Algebra.ofId K L) (f x) (by
    change Polynomial.aeval (f x) m = 0
    rw [Polynomial.aeval_algHom_apply, ← hpq]
    exact (map_eq_zero f).mpr (minpoly.aeval K x))
  letI : Algebra R F := b.toRingHom.toAlgebra
  letI : Algebra R L := a.toRingHom.toAlgebra
  letI : IsScalarTower K R F := IsScalarTower.of_algHom b
  letI : IsScalarTower K R L := IsScalarTower.of_algHom a
  letI : Algebra.IsAlgebraic R F := Algebra.IsAlgebraic.tower_top (K := K) R
  let g : F →ₐ[R] L := IsAlgClosed.lift
  have hroot : f x = g y := by
    have hg := g.commutes (AdjoinRoot.root m)
    change g (b (AdjoinRoot.root m)) = a (AdjoinRoot.root m) at hg
    have hb : b (AdjoinRoot.root m) = y := AdjoinRoot.liftAlgHom_root m _ _ _
    have ha : a (AdjoinRoot.root m) = f x := AdjoinRoot.liftAlgHom_root m _ _ _
    rw [hb, ha] at hg
    exact hg.symm
  have hmap : f.comp (Ideal.Quotient.mkₐ K p.asIdeal) =
      (g.restrictScalars K).comp (Ideal.Quotient.mkₐ K q.asIdeal) := ht hroot
  apply MaximalSpectrum.ext
  ext z
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  have h := AlgHom.congr_fun hmap z
  change f (Ideal.Quotient.mk p.asIdeal z) = g (Ideal.Quotient.mk q.asIdeal z) at h
  rw [← map_eq_zero_iff f f.injective, h, map_eq_zero_iff g g.injective]

end GonalityDensity

#print axioms GonalityDensity.residue_minpoly_injective_of_geometric_separator
