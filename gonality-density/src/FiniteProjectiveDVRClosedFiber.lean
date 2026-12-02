import PrincipalClosedFiberConnected

/-!
# Closed fibres of finite covers of the projective line over a DVR
-/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Scheme.Modules

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {k : Type u} [Field k] [Algebra R k]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "F" => (X ↘ Spec (CommRingCat.of R))
local notation "c" => Spec.map (CommRingCat.ofHom (algebraMap R k))

/-- A flat proper scheme finite over the projective line and with geometrically integral
generic fibre has a connected closed fibre over the given residue field. -/
theorem finiteToProjectiveLine_principalClosedFiber_connectedSpace
    (j : X ⟶ projectiveLine R) [IsFinite j] [j.IsOver (Spec (.of R))]
    [Flat F] [IsProper F]
    [GeometricallyIntegral (pullback.snd F (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    (hq : Function.Surjective (algebraMap R k)) :
    ConnectedSpace (pullback F c : Scheme.{u}) := by
  have : Surjective F := properSurjective_of_geometricallyIntegral_generic R K
  have : Nonempty (pullback F c : Scheme.{u}) := (pullback.snd F c).surjective.nonempty
  have : X.IsSeparated := ⟨by
    rw [← terminal.comp_from F]
    infer_instance⟩
  let U₀ : (projectiveLine R).Opens := Proj.basicOpen _ (projectiveLine.coord R 0)
  let V₀ : (projectiveLine R).Opens := Proj.basicOpen _ (projectiveLine.coord R 1)
  let U := j ⁻¹ᵁ U₀
  let V := j ⁻¹ᵁ V₀
  have hU : IsAffineOpen U := (projectiveLine.isAffineOpen_basicOpen_coord R 0).preimage j
  have hV : IsAffineOpen V := (projectiveLine.isAffineOpen_basicOpen_coord R 1).preimage j
  have hUV : U ⊔ V = ⊤ := by
    change j ⁻¹ᵁ U₀ ⊔ j ⁻¹ᵁ V₀ = ⊤
    rw [← Scheme.Hom.preimage_sup, show U₀ ⊔ V₀ = ⊤ from
      projectiveLine.basicOpen_coord_sup_eq_top R, Scheme.Hom.preimage_top]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hKer : RingHom.ker (algebraMap R k) = Ideal.span {π} := by
    rw [IsLocalRing.ker_eq_maximalIdeal _ hq]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hFin := finite_cohomology_of_isFinite_to_projectiveLine R j
    (SheafOfModules.unit X.ringCatSheaf) 1
  exact principalClosedFiber_connectedSpace hq π hKer U V hUV hU hV (hU.inf hV) hFin
    (properGlobalSections_bijective_of_geometricallyIntegral_generic R K).surjective

#print axioms finiteToProjectiveLine_principalClosedFiber_connectedSpace

end
end NajmanSupersingular.YOneModel
