import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.Norm.Projective
import TauCeti.RingTheory.LocalRing.Module

/-! # Divisibility of the norm at a chosen image -/

open TensorProduct

namespace GonalityDensity

/-- The image of an element along an algebra map divides the specialized norm.
Apply Cayley--Hamilton after killing that image in the target. -/
theorem map_dvd_algebraMap_norm {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Module.Free R A] [Module.Finite R A]
    (φ : A →ₐ[R] S) (a : A) :
    φ a ∣ algebraMap R S (Algebra.norm R a) := by
  let I := Ideal.span {φ a}
  let q := Ideal.Quotient.mkₐ R I
  have ha : (q.comp φ) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hn := (q.comp φ).algebraMap_norm_eq_zero_of_map_eq_zero ha
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change algebraMap S (S ⧸ I) (algebraMap R S (Algebra.norm R a)) = 0
  rwa [← IsScalarTower.algebraMap_apply]

/-- Over a local target, an evaluation on any one sheet divides the specialized norm of
a finite projective algebra. The chosen sheet need not be part of a splitting. -/
theorem map_dvd_algebraMap_projectiveNorm {R A S : Type*}
    [CommRing R] [CommRing A] [CommRing S] [IsLocalRing S]
    [Algebra R A] [Algebra R S] [Module.Projective R A] [Module.Finite R A]
    (φ : A →ₐ[R] S) (a : A) :
    φ a ∣ algebraMap R S (Algebra.projectiveNorm R a) := by
  let ψ : S ⊗[R] A →ₐ[S] S :=
    Algebra.TensorProduct.lift (AlgHom.id S S) φ (fun x y ↦ Commute.all ((AlgHom.id S S) x) (φ y))
  let b : S ⊗[R] A := (1 : S) ⊗ₜ[R] a
  have hFree : Module.Free S (S ⊗[R] A) := Module.free_of_projective_of_isLocalRing
  have h := map_dvd_algebraMap_norm ψ b
  have hψ : ψ b = φ a := by
    dsimp only [ψ, b]
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul]
  have hn : Algebra.norm S b = algebraMap R S (Algebra.projectiveNorm R a) := by
    rw [← Algebra.projectiveNorm_eq_norm, Algebra.projectiveNorm_baseChange_tmul]
  simpa [hψ, hn] using h

end GonalityDensity

#print axioms GonalityDensity.map_dvd_algebraMap_norm
#print axioms GonalityDensity.map_dvd_algebraMap_projectiveNorm
