import Theorem11ArithmeticWithoutSection
import Theorem11AgreementDVR
import Theorem11GeometricGonality

/-! # The agreement-point density bound on a good reduction model with a finite pencil -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Theorem11
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R ℚ] [IsFractionRing R ℚ] [PerfectField (ResidueField R)]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyIntegral f]
local notation "κ[" R "]" => ResidueField R
local notation "Ω[" R "]" => AlgebraicClosure (ResidueField R)
variable {k : Type} [Field k] [Finite k] [Algebra κ[R] k] [Algebra k Ω[R]]
  [IsScalarTower κ[R] k Ω[R]] [IsGalois k Ω[R]]
local notation "cₗ[" R "," L "," f "]" => pullback.fst (SectionFive.residueExtensionBase (R := R) (k := L)) f
local notation "g₀[" R "]" => Spec.algebraMap κ[R] Ω[R]
local notation "C[" R "," f "]" => pullback (cₗ[R,κ[R],f]) g₀[R]
local notation "c[" R "," f "]" => pullback.snd (cₗ[R,κ[R],f]) g₀[R]

/-- On a smooth proper model admitting a finite pencil, the agreement points in the
geometric prime residue fibre bound the degrees occurring infinitely often over ℚ. -/
theorem pointsOfDegree_finite_of_agreement_of_finitePencil
    (j : X ⟶ projectiveLine R) [IsFinite j] (hj : j ≫ (projectiveLine R ↘ Spec (.of R)) = f)
    (p : ℕ) [Fact p.Prime] [CharP κ[R] p] [CharP k p] [CharP Ω[R] p]
    (e : ℕ) (he : Nat.card k = p ^ e) (hp : Nat.card κ[R] = p) (hpos : 0 < e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of Ω[R]) ⟶ C[R,f]))
    (hx : ∀ l, x l ≫ c[R,f] = 𝟙 _)
    (hDistinct : ∀ l ∈ S, ∀ t ∈ S, l ≠ t → x l (closedPoint Ω[R]) ≠ x t (closedPoint Ω[R]))
    (τ : C[R,f] ⟶ C[R,f]) [IsIso τ] (hτ : τ ≫ c[R,f] = c[R,f])
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ SectionFive.primeGeometricFrobeniusIterate (cₗ[R,κ[R],f]) g₀[R] hp e)
    (d : ℕ) (hd : (Real.sqrt (p ^ e : ℕ) + 1)^2 * (d : ℝ) < S.card) :
    (SporadicLifts.pointsOfDegree (pullback.fst (Spec.algebraMap R ℚ) f) d).Finite := by
  obtain ⟨y, τq, hIso, hy, hyDistinct, hτq, hyAgree⟩ :=
    exists_agreement_on_residueExtension (k := k) f p e he hp S x hx hDistinct τ hτ hAgree
  have hgon := geometric_agreement_gonality (cₗ[R,k,f]) p e he hpos S y hy hyDistinct τq hτq hyAgree
  have hlt := lt_gonality_of_density_threshold hgon hd
  rw [fieldMorphismGonality_eq_of_isoOver (residueExtensionGeometricIso (k := k) (K := Ω[R]) f)
    (residueExtensionGeometricIso_hom_over (k := k) (K := Ω[R]) f)] at hlt
  by_contra hInf
  have H := varyingResidueDivisorFamily_of_infinite_of_geometricSpecial (k := k) f j hj d hlt hInf
  have h := SectionFive.agreement_count_of_hasVaryingResidueDivisorFamily
    (cₗ[R,k,f]) d H p e he S y hy hyDistinct τq hτq hyAgree
  rw [he] at h
  exact hd.not_ge h

#print axioms pointsOfDegree_finite_of_agreement_of_finitePencil

end
end Theorem11
