import DensityCubeAbelianProjectivity
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-! # Polynomial projective embeddings from the native projectivity predicate -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {J M : Type u} [AddCommMonoid M] [Module R M]
    (b : Module.Basis J R M)

local notation "SymGrad" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
local notation "PolyGrad" => MvPolynomial.homogeneousSubmodule J R
local notation "basisPoly" => _root_.SymmetricAlgebra.equivMvPolynomial b

/-- The graded inverse sends symmetric-algebra projective space to polynomial projective space. -/
def polynomialProjOfSymmetric :
    Proj SymGrad ⟶ Proj PolyGrad := by
  let ψ : PolyGrad →+*ᵍ SymGrad :=
    { toRingHom := (basisPoly).symm.toRingHom
      map_mem := fun {n} {x} hx ↦
        (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M
          b n ((basisPoly).symm x)).mp (by
            rw [AlgEquiv.apply_symm_apply]
            exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hx) }
  exact Proj.map ψ (HomogeneousIdeal.irrelevant_le_map_of_surjective ψ (basisPoly).symm.surjective)

private theorem isClosedImmersion_polynomialProjOfSymmetric :
    IsClosedImmersion (polynomialProjOfSymmetric R b) := by
  unfold polynomialProjOfSymmetric
  exact Proj.isClosedImmersion_map _ _ (basisPoly).symm.surjective

private theorem polynomialProjOfSymmetric_toSpecCoeff :
    polynomialProjOfSymmetric R b ≫ Proj.toSpecCoeff PolyGrad =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
  rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  unfold polynomialProjOfSymmetric
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  change (basisPoly).symm (algebraMap R (MvPolynomial J R) r) = algebraMap R _ r
  exact (basisPoly).symm.commutes r

variable {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- A projective scheme admits a closed embedding into polynomial projective space on
at least two coordinates, over the specified base. -/
theorem exists_polynomialClosedEmbedding_of_isProjectiveOver [X.IsProjectiveOver R] :
    ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 2))) R)),
      IsClosedImmersion i ∧
        i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 2))) R) =
          X ↘ Spec (.of R) := by
  obtain ⟨n, i, hi, hiR⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (R := R) (X := X)
  let b : Module.Basis (ULift.{u} (Fin (n + 2))) R (Fin (n + 2) → R) :=
    (Pi.basisFun R (Fin (n + 2))).reindex Equiv.ulift.symm
  have hι := isClosedImmersion_polynomialProjOfSymmetric R b
  refine ⟨n, i ≫ polynomialProjOfSymmetric R b, inferInstance, ?_⟩
  rw [Category.assoc, polynomialProjOfSymmetric_toSpecCoeff]
  exact comp_over i _

#print axioms exists_polynomialClosedEmbedding_of_isProjectiveOver

end
end GonalityDensity
