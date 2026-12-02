import IgusaUncompletedBranch
import IgusaChartActionTensor

/-! # Maps from the spectra of the uncompleted local rings into the global tower -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IgusaChartAction IgusaPrimitiveChart IgusaPrimitiveDivisor
namespace IgusaBranchProjection
noncomputable section
universe u

variable {S : Scheme.{u}} {A : Type u} [CommRing A] {g : Spec (.of A) ⟶ S}
  {F : EllipticCurveGeom S} {E : EllipticCurveGeom (Spec (.of A))}
  (Q : FamilyPullback E F g) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)
private abbrev hA := Scheme.natCast_eq_zero_of_hom g hS

local instance affine (h : (p : Γ(Spec (.of A), ⊤)) = 0) (n : ℕ) : IsAffine (primitiveIdeal E p h n).subscheme := by
  have := (finite_flat E p h n).1
  exact isAffine_of_isAffineHom (structureMap E p h n)

/-- The map from the spectrum of the uncompleted primitive algebra to the global cover. -/
def fromRing (n : ℕ) : Spec (.of (residualSections (E := E) p (hA (g := g) p hS) n)) ⟶
    (primitiveIdeal F p hS n).subscheme :=
  (primitiveIdeal E p (hA (g := g) p hS) n).subscheme.isoSpec.inv ≫ primitiveProjection Q p hS n

theorem cartesian (n : ℕ) :
    let _ := affineAlgebra (structureMap E p (hA (g := g) p hS) n)
    IsPullback (fromRing Q p hS n) (Spec.map (CommRingCat.ofHom
      (algebraMap A (residualSections (E := E) p (hA (g := g) p hS) n)))) (structureMap F p hS n) g := by
  let Z := (primitiveIdeal E p (hA (g := g) p hS) n).subscheme
  let f := structureMap E p (hA (g := g) p hS) n
  exact (primitiveProjection_isPullback Q p hS n).of_iso Z.isoSpec (.refl _) (.refl _) (.refl _)
    (by simp [fromRing,Z]) (by simp only [Iso.refl_hom, Category.comp_id]; exact (affineAlgebra_spec f).symm)
    (by simp) (by simp)

instance dominant [IsReduced S] [IsDominant g] [QuasiCompact g] (n : ℕ) : IsDominant (fromRing Q p hS n) := by
  have H := (cartesian Q p hS n).flip
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  have := (finite_flat F p hS n).2
  have : IsSchemeTheoreticallyDominant (fromRing Q p hS n) := .of_isPullback H
  have : QuasiCompact (fromRing Q p hS n) := MorphismProperty.of_isPullback H inferInstance
  infer_instance

instance preimmersion [IsPreimmersion g] (n : ℕ) : IsPreimmersion (fromRing Q p hS n) :=
  MorphismProperty.of_isPullback (cartesian Q p hS n).flip inferInstance

/-- The arithmetic inclusion of the two uncompleted local rings is exactly the
global forgetful morphism on these spectra. -/
theorem forget (n : ℕ) :
    let _ := residualTransitionAlgebra (E := E) p (hA (g := g) p hS) n
    fromRing Q p hS (n+1) ≫ primitiveForget F p hS n =
      Spec.map (CommRingCat.ofHom (algebraMap (residualSections (E := E) p (hA (g := g) p hS) n)
        (residualSections (E := E) p (hA (g := g) p hS) (n+1)))) ≫ fromRing Q p hS n := by
  let t := primitiveForget E p (hA (g := g) p hS) n
  change (_ ≫ _) ≫ _ = Spec.map t.appTop ≫ _ ≫ _
  rw [Category.assoc, primitiveProjection_forget, ← Category.assoc, ← Scheme.isoSpec_inv_naturality t,
    Category.assoc]

/-- The same compatibility, stated directly with the homomorphism on global sections. -/
theorem forget_appTop (n : ℕ) :
    fromRing Q p hS (n+1) ≫ primitiveForget F p hS n =
      Spec.map (primitiveForget E p (hA (g := g) p hS) n).appTop ≫ fromRing Q p hS n :=
  forget Q p hS n

/-- The closed point of a local primitive algebra lies above the chosen closed point of the base. -/
theorem center [IsLocalRing A] (n : ℕ)
    [IsLocalRing (residualSections (E := E) p (hA (g := g) p hS) n)] :
    structureMap F p hS n (fromRing Q p hS n (closedPoint _)) = g (closedPoint A) := by
  let B := residualSections (E := E) p (hA (g := g) p hS) n
  let t := structureMap E p (hA (g := g) p hS) n
  let _ := affineAlgebra t
  have : IsFinite t := (finite_flat E p _ n).1
  have : Module.Finite A B := affineAlgebra_finite t
  have := Algebra.IsIntegral.of_finite A B
  have hc : PrimeSpectrum.comap (algebraMap A B) (closedPoint B) = closedPoint A :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) (maximalIdeal B)))
  exact (congrArg (fun m => m (closedPoint B)) (cartesian Q p hS n).w).trans (congrArg g hc)

end
end IgusaBranchProjection
