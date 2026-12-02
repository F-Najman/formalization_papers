import Theorem12FullLevelDegree
import Theorem12CongruenceIndexGeometric
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-! The corrected second Frobenius and its comparison diamond on a marked principal component. -/

namespace Theorem12

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameAction Theorem12FullLevel
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K k : Type} [Field K] [Field k] [IsAlgClosed K] {N p : ℕ}
    [NeZero N] [Fact p.Prime] [CharP k p] [CharP K p]
    (T : Mark K p N) (g : Spec (.of K) ⟶ Spec (.of k)) (hk : (N : k) ≠ 0)
    (hp : Nat.card k = p ^ 1)

private abbrev fullFrobenius :=
  twistedFullLevelFrobeniusSquared g hk T.tame T.fine p hp

/-- The normalized comparison diamond on the connected principal component. -/
def componentDiamond : T.base ≅ T.base :=
  componentIso T.tame T.fine T.point (tameComponent_stable T) (normalizedScalarMatrix T.tame p)

@[reassoc]
theorem componentDiamond_hom_inclusion :
    (componentDiamond T).hom ≫ T.inclusion =
      T.inclusion ≫ (normalizedScalarDiamond T.tame T.fine p).hom := by
  rw [normalizedScalarDiamond_eq_schemeIso_sl]
  exact componentMap_over T.tame T.fine T.point (tameComponent_stable T) _

instance componentDiamond_over : (componentDiamond T).hom.IsOver (Spec (.of K)) := ⟨by
  change (componentDiamond T).hom ≫ T.inclusion ≫ (fullLevelSchemeOver K N T.tame T.fine).hom =
    T.inclusion ≫ (fullLevelSchemeOver K N T.tame T.fine).hom
  rw [componentDiamond_hom_inclusion_assoc, normalizedScalarDiamond_eq_schemeIso_sl, schemeIso_over]⟩

private theorem fullMaps_agree (s : SupersingularModel K p)
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) s.equation.toEllipticCurveGeom))) :
    classifyFullLevel α ≫ fullFrobenius T g hk hp =
      classifyFullLevel α ≫ (normalizedScalarDiamond T.tame T.fine p).hom := by
  classical
  let ζ := fullLevelWeilPairing s.equation N T.tame α
  let a : OrientedLevel s.equation N T.tame ζ := ⟨α, rfl⟩
  exact fullLevelSchemeFrobeniusSquared_eq_diamond_at_supersingular
    g hk T.tame T.fine p hp s.equation s.supersingular a

private theorem fullMaps_agree_apply (s : SupersingularModel K p)
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj
      (op (EllObj.mk (Spec (.of K)) (𝟙 _) s.equation.toEllipticCurveGeom))) :
    fullFrobenius T g hk hp (classifyFullLevel α (closedPoint K)) =
      (normalizedScalarDiamond T.tame T.fine p).hom (classifyFullLevel α (closedPoint K)) :=
  congrArg (fun f : Spec (.of K) ⟶ fullLevelScheme K N ↦ f (closedPoint K))
    (fullMaps_agree T g hk hp s α)

private theorem fullFrobenius_point_mem :
    fullFrobenius T g hk hp T.point ∈ componentOpen K N T.tame T.fine T.point := by
  rw [fullMaps_agree_apply T g hk hp T.model T.marking, normalizedScalarDiamond_eq_schemeIso_sl]
  exact tameComponent_stable T _

private theorem fullFrobenius_mapsTo_component :
    Set.MapsTo (fullFrobenius T g hk hp)
      (componentOpen K N T.tame T.fine T.point) (componentOpen K N T.tame T.fine T.point) := by
  have ha := fullFrobenius_point_mem T g hk hp
  rw [← SetLike.mem_coe, componentOpen_coe] at ha
  rw [componentOpen_coe]
  intro y hy
  exact connectedComponent_eq ha ▸ (fullFrobenius T g hk hp).continuous.image_connectedComponent_subset T.point
    ⟨y, hy, rfl⟩

private theorem componentFrobenius_range :
    Set.range (T.inclusion ≫ fullFrobenius T g hk hp) ⊆ Set.range T.inclusion := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, fullFrobenius_mapsTo_component T g hk hp x.property⟩, rfl⟩

/-- Corrected second Frobenius on the marked component. -/
def componentFrobenius : T.base ⟶ T.base :=
  IsOpenImmersion.lift T.inclusion _ (componentFrobenius_range T g hk hp)

@[reassoc]
theorem componentFrobenius_inclusion :
    componentFrobenius T g hk hp ≫ T.inclusion = T.inclusion ≫ fullFrobenius T g hk hp :=
  IsOpenImmersion.lift_fac _ _ _

instance componentFrobenius_over : (componentFrobenius T g hk hp).IsOver (Spec (.of K)) := ⟨by
  change componentFrobenius T g hk hp ≫ T.inclusion ≫ (fullLevelSchemeOver K N T.tame T.fine).hom =
    T.inclusion ≫ (fullLevelSchemeOver K N T.tame T.fine).hom
  rw [componentFrobenius_inclusion_assoc, ← universalFamily_structureMap K N T.tame T.fine]
  exact congrArg (T.inclusion ≫ ·) (twistedFullLevelFrobeniusSquared_over g hk T.tame T.fine p hp)⟩

/-- Agreement at every supersingular center of the marked component. -/
theorem componentFrobenius_eq_diamond (x : T.SupersingularPointsOn) :
    componentFrobenius T g hk hp ⟨x.val,x.property.1⟩ =
      (componentDiamond T).hom ⟨x.val,x.property.1⟩ := by
  apply Subtype.ext
  change T.inclusion (componentFrobenius T g hk hp _) = T.inclusion ((componentDiamond T).hom _)
  let y : T.base := ⟨x.val,x.property.1⟩
  change (componentFrobenius T g hk hp ≫ T.inclusion) y = ((componentDiamond T).hom ≫ T.inclusion) y
  rw [componentFrobenius_inclusion, componentDiamond_hom_inclusion]
  obtain ⟨s,α,h⟩ := x.property.2
  change fullFrobenius T g hk hp x.val = (normalizedScalarDiamond T.tame T.fine p).hom x.val
  rw [← h]
  exact fullMaps_agree_apply T g hk hp s α

/-- Corrected Frobenius preserves the component and the restriction square is Cartesian. -/
theorem componentFrobenius_isPullback :
    IsPullback (componentFrobenius T g hk hp) T.inclusion T.inclusion
      (twistedFullLevelFrobeniusSquared g hk T.tame T.fine p hp) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (componentFrobenius_inclusion T g hk hp).symm
  let F := fullFrobenius T g hk hp
  have : IsUniversalHomeomorphism F :=
    twistedFullLevelFrobeniusSquared_isUniversalHomeomorphism g hk T.tame T.fine p hp
  let e := IsUniversalHomeomorphism.homeomorph F
  have hx : connectedComponent (e T.point) = connectedComponent T.point :=
    (connectedComponent_eq (by
      have h := fullFrobenius_point_mem T g hk hp
      rwa [← SetLike.mem_coe, componentOpen_coe] at h)).symm
  ext z
  change F z ∈ Set.range T.inclusion ↔ z ∈ Set.range T.inclusion
  have hr : Set.range T.inclusion = connectedComponent T.point := by
    change Set.range (componentOpen K N T.tame T.fine T.point).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe]
  rw [hr]
  change e z ∈ connectedComponent T.point ↔ z ∈ connectedComponent T.point
  calc
    _ ↔ e z ∈ e '' connectedComponent T.point := by rw [e.image_connectedComponent, hx]
    _ ↔ _ := e.injective.mem_set_image

instance componentFrobenius_universalHomeomorphism :
    IsUniversalHomeomorphism (componentFrobenius T g hk hp) :=
  MorphismProperty.of_isPullback (componentFrobenius_isPullback T g hk hp).flip
    (twistedFullLevelFrobeniusSquared_isUniversalHomeomorphism g hk T.tame T.fine p hp)

/-- Corrected Frobenius on the marked component has function-field degree p². -/
theorem componentFrobenius_functionField_degree :
    Module.finrank ((componentFrobenius T g hk hp).functionFieldAlgHom K).fieldRange
      T.base.functionField = p^2 :=
  twistedFullLevelFrobeniusSquared_functionField_degree g hk T.tame T.fine p hp
    (componentFrobenius_isPullback T g hk hp).flip

#print axioms componentFrobenius_eq_diamond
#print axioms componentFrobenius_isPullback
#print axioms componentFrobenius_functionField_degree

end
end Theorem12
