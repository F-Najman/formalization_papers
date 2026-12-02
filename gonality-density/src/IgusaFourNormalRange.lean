import IgusaFourFinite

/-!
# Normality and the affine level-four conic chart

An injective map from a normal affine coordinate ring to the conic chart is
surjective if its image contains the j-invariant and generates the conic
function field.
-/

open TauCeti WeierstrassCurve Polynomial

namespace IgusaLevelFour

/-- An integrally closed subring of the conic chart that contains the
j-invariant and generates the conic function field equals the chart. -/
theorem conicOpen_surjective_of_normal_of_generic_field
    (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {R : Type*} [CommRing R] [IsDomain R] [Algebra K R] [IsIntegrallyClosed R]
    (b : R →ₐ[K] ConicOpenRing K) (hb : Function.Injective b)
    (hj : (scaledLegendre 1 (conicOpenParameter K)).j ∈ b.range)
    (hfield : ∀ J : IntermediateField K (RatFunc K),
      Set.range (fun r : R ↦ conicOpenToRatFunc K (b r)) ⊆ (J : Set (RatFunc K)) → J = ⊤) :
    Function.Surjective b := by
  obtain ⟨jR, hjR⟩ := hj
  change b jR = (scaledLegendre 1 (conicOpenParameter K)).j at hjR
  let f : K[X] →ₐ[K] R := aeval jR
  have hf : b.toRingHom.comp f.toRingHom = (conicOpenJMap K).toRingHom :=
    RingHom.ext fun q ↦ by
      change b (aeval jR q) = aeval (scaledLegendre 1 (conicOpenParameter K)).j q
      rw [← aeval_algHom_apply b, hjR]
  have hInt (x : ConicOpenRing K) : b.toRingHom.IsIntegralElem x := by
    have hx := (conicOpen_j_finite K).to_isIntegral x
    rw [← hf] at hx
    exact hx.of_comp
  let c : ConicOpenRing K →ₐ[K] RatFunc K :=
    { conicOpenToRatFunc K with
      commutes' := fun a ↦ by
        change conicOpenToRatFunc K (algebraMap K (ConicOpenRing K) a) =
          algebraMap K (RatFunc K) a
        rw [IsScalarTower.algebraMap_apply K K[X] (ConicOpenRing K),
          conicOpenToRatFunc_algebraMap, ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)] }
  let g : R →ₐ[K] RatFunc K := c.comp b
  have hg : Function.Injective g := (conicOpenToRatFunc_injective K).comp hb
  let i : FractionRing R →ₐ[K] RatFunc K := IsFractionRing.liftAlgHom hg
  have hi (r : R) : i (algebraMap R (FractionRing R) r) = c (b r) :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hg r
  have hiComp : i.toRingHom.comp (algebraMap R (FractionRing R)) =
      c.toRingHom.comp b.toRingHom := RingHom.ext hi
  have htop : i.fieldRange = ⊤ := by
    apply hfield
    rintro _ ⟨r, rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨algebraMap R (FractionRing R) r, hi r⟩
  intro x
  have hx : c x ∈ i.fieldRange := by rw [htop]; exact IntermediateField.mem_top
  obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.mp hx
  have hzIntegral : IsIntegral R z := by
    change (algebraMap R (FractionRing R)).IsIntegralElem z
    apply RingHom.IsIntegralElem.of_map (g := i.toRingHom) i.injective
    rw [hiComp]
    change (c.toRingHom.comp b.toRingHom).IsIntegralElem (i z)
    rw [hz]
    exact (hInt x).map c.toRingHom
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzIntegral
  exact ⟨r, (conicOpenToRatFunc_injective K) ((hi r).symm.trans ((congrArg i hr).trans hz))⟩

#print axioms conicOpen_surjective_of_normal_of_generic_field

end IgusaLevelFour
