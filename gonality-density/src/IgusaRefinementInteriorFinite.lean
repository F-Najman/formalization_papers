import IgusaFiniteJInteriorHesse
import TauCeti.FieldTheory.FunctionField.AffineModel.Place
import TauCeti.RingTheory.RegularLocalRing.Normal

/-! # The finite-j affine ring and its places -/
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal
open IgusaAuxiliaryOrdinary IgusaFiniteJInterior IgusaModularDegree
open scoped IntermediateField

namespace IgusaRefinementInterior
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {p N : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] (T : Mark K p N)

private def coordinateMap : K[X] →+* Γ(T.base, ⊤) :=
  Polynomial.eval₂RingHom (Scheme.Modules.baseRingToGlobalSections K T.base) (markedFamily T).curve.j

private theorem coordinateMap_finite : (coordinateMap T).Finite := by
  let q := Spec.map (CommRingCat.ofHom (coordinateMap T))
  have : IsAffine T.base := component_affine K N T.tame T.fine T.point
  have hq : affineJ T = T.base.toSpecΓ ≫ q := rfl
  have hq' : q = T.base.isoSpec.inv ≫ affineJ T := by
    rw [hq, ← Category.assoc, Scheme.isoSpec_inv_toSpecΓ, Category.id_comp]
  have : IsFinite (affineJ T) := isFinite_affineJ T
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (coordinateMap T))).mp
  change IsFinite q
  rw [hq']
  infer_instance

/-- The coordinate ring of any marked tame affine component is Dedekind. -/
theorem affineRing_dedekind : IsDedekindDomain Γ(T.base, ⊤) := by
  let X := T.base
  let m := T.baseMap
  have : IsAffine X := component_affine K N T.tame T.fine T.point
  have : SmoothOfRelativeDimension 1 m := component_smooth K N T.tame T.fine T.point
  have : Smooth m := SmoothOfRelativeDimension.smooth 1 m
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian m
  have hU : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, hU⟩
  have : IsRegularRing Γ(X, ⊤) := (isRegularRing_iff_isRegularLocalRing_stalk hU).mpr
    fun y _ ↦ isRegularLocalRing_stalk_of_smooth m y
  have : IsIntegrallyClosed Γ(X, ⊤) := TauCeti.IsRegularRing.isIntegrallyClosed _
  let : Algebra K[X] Γ(X, ⊤) := (coordinateMap T).toAlgebra
  have : Module.Finite K[X] Γ(X, ⊤) := coordinateMap_finite T
  have : Ring.DimensionLEOne Γ(X, ⊤) := Ring.DimensionLEOne.of_isIntegral K[X] Γ(X, ⊤)
  exact { }

/-- A place at which the actual modular j-function is regular contains the global
coordinate ring of the marked affine component. -/
theorem affineRing_mem_integers (P : Place K T.base.functionField)
    (hP : 0 ≤ P.ord (tameJ T)) (r : Γ(T.base, ⊤)) :
    algebraMap Γ(T.base, ⊤) T.base.functionField r ∈ P.integers := by
  let B := Γ(T.base, ⊤)
  let F := T.base.functionField
  let j : B := (markedFamily T).curve.j
  let ρ := coordinateMap T
  have hfin : ρ.Finite := coordinateMap_finite T
  let : Algebra K[X] B := ρ.toAlgebra
  let φ : K[X] →+* F := (algebraMap B F).comp ρ
  let : Algebra K[X] F := φ.toAlgebra
  let : IsScalarTower K[X] B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite K[X] B := hfin
  have hInt : IsIntegral K[X] (algebraMap B F r) :=
    (Algebra.IsIntegral.isIntegral r).map (IsScalarTower.toAlgHom K[X] B F)
  apply P.mem_integers_of_isIntegral (R := K[X]) _ hInt
  intro a
  change φ a ∈ P.integers
  have he : φ = (Polynomial.aeval (R := K) (tameJ T)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change algebraMap B F (ρ (C c)) = _
      have h : ((Polynomial.aeval (R := K) (tameJ T)).toRingHom) (C c) =
          algebraMap K F c := aeval_C (x := tameJ T) c
      rw [h]
      simp only [ρ, coordinateMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · change algebraMap B F (ρ X) = _
      simp only [ρ, coordinateMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact (aeval_X (tameJ T)).symm
  rw [he]
  exact (P.adjoin_le_integers_iff.mpr (P.mem_integers_iff_ord_nonneg.mpr hP))
    _ (aeval_mem_adjoin_singleton K (tameJ T))

#print axioms affineRing_dedekind
#print axioms affineRing_mem_integers

end
end IgusaRefinementInterior
