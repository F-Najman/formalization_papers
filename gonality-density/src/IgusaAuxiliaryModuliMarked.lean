import IgusaAuxiliaryModuli
import IgusaMarkedJointAction

/-! # Restriction of the supersingular marking in the auxiliary-level comparison -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameAction IsLocalRing
open IgusaMarkedTower
open scoped MatrixGroups

namespace IgusaAuxiliaryModuli

noncomputable section

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M] (T : Mark K p M)
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N)

/-- The chosen supersingular model with its full marking restricted to the smaller fine level. -/
def reduceMark : Mark K p N where
  tame := hN
  fine := h3N
  representative := ⟨T.model, (restrictLevel hNM hN T.tame).app _ T.marking⟩

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[simp] theorem reduceMark_point :
    (reduceMark T hNM hN h3N).point = forgetLevel hNM hN T.tame h3N T.fine T.point := by
  exact (congrArg (fun (f : Spec (.of K) ⟶ fullLevelScheme K N) ↦ f (closedPoint K))
    (classify_forgetLevel hNM hN T.tame h3N T.fine T.marking)).symm

local notation "T'" => reduceMark T hNM hN h3N
local notation "f" => forgetLevel hNM hN T.tame h3N T.fine

/-- The morphism of the two modular components selected by the compatible markings. -/
def forgetMarkedBase : T.base ⟶ (T').base :=
  IsOpenImmersion.lift (T').inclusion (T.inclusion ≫ f) (by
    rintro z ⟨w, rfl⟩
    have hw : T.inclusion w ∈ connectedComponent T.point := by
      rw [← componentOpen_coe K M T.tame T.fine T.point]
      exact w.property
    have hz : f (T.inclusion w) ∈ connectedComponent (f T.point) :=
      (f).continuous.mapsTo_connectedComponent T.point hw
    rw [← reduceMark_point T hNM hN h3N, ← componentOpen_coe K N hN h3N (T').point] at hz
    exact ⟨⟨_, hz⟩, rfl⟩)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] theorem forgetMarkedBase_over :
    forgetMarkedBase T hNM hN h3N ≫ (T').inclusion = T.inclusion ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

private def inclusionFamily {d : ℕ} [NeZero d] (S : Mark K p d) :
    componentFamily K d S.tame S.fine S.point ⟶ universalFamily K d S.tame S.fine :=
  (universalFamily K d S.tame S.fine).baseChangeFunctorHom (Over.mk S.inclusion)


/-- The chosen pointed elliptic family pulls back along restriction of the marked tame level. -/
def forgetMarkedFamily :
    componentFamily K M T.tame T.fine T.point ⟶ componentFamily K N (T').tame (T').fine (T').point :=
  EllObj.Hom.lift (inclusionFamily T') (inclusionFamily T ≫ forgetFamily hNM hN T.tame h3N T.fine)
    (forgetMarkedBase T hNM hN h3N) (forgetMarkedBase_over T hNM hN h3N)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[simp] theorem forgetMarkedFamily_base :
    (forgetMarkedFamily T hNM hN h3N).base = forgetMarkedBase T hNM hN h3N := rfl

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] private theorem forgetMarkedFamily_comp :
    forgetMarkedFamily T hNM hN h3N ≫ inclusionFamily T' =
      inclusionFamily T ≫ forgetFamily hNM hN T.tame h3N T.fine :=
  EllObj.Hom.lift_comp _ _ _ _

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The comparison of components defined by compatible supersingular markings is finite étale. -/
theorem finiteEtale_forgetMarkedBase :
    IsFinite (forgetMarkedBase T hNM hN h3N) ∧ Etale (forgetMarkedBase T hNM hN h3N) := by
  let g := forgetMarkedBase T hNM hN h3N
  have ⟨_, _⟩ := finiteEtale_forgetLevel hNM hN T.tame h3N T.fine
  have : IsClosedImmersion T.inclusion := by
    apply IsClosedImmersion.of_isPreimmersion
    change IsClosed (Set.range (componentOpen K M T.tame T.fine T.point).ι)
    rw [Scheme.Opens.range_ι, componentOpen_coe]
    exact isClosed_connectedComponent
  have h : g ≫ (T').inclusion = T.inclusion ≫ f := forgetMarkedBase_over T hNM hN h3N
  have : IsFinite (g ≫ (T').inclusion) := h ▸ (inferInstance : IsFinite (T.inclusion ≫ f))
  have : Etale (g ≫ (T').inclusion) := h ▸ (inferInstance : Etale (T.inclusion ≫ f))
  exact ⟨IsFinite.of_comp g (T').inclusion, Etale.of_comp g (T').inclusion⟩

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The comparison reaches the entire lower marked component. -/
theorem surjective_forgetMarkedBase : Surjective (forgetMarkedBase T hNM hN h3N) := by
  let g := forgetMarkedBase T hNM hN h3N
  have ⟨_, _⟩ := finiteEtale_forgetMarkedBase T hNM hN h3N
  refine ⟨Set.range_eq_univ.mp ((IsClopen.eq_univ ?_) ?_)⟩
  · exact ⟨g.isClosedMap.isClosed_range, g.isOpenMap.isOpen_range⟩
  · exact Set.range_nonempty g

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The marked base maps agree over the ground field. -/
@[reassoc] theorem forgetMarkedBase_baseMap :
    forgetMarkedBase T hNM hN h3N ≫ (T').baseMap = T.baseMap := by
  let sN : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN h3N).hom
  let sM : fullLevelScheme K M ⟶ Spec (.of K) := (fullLevelSchemeOver K M T.tame T.fine).hom
  have hs : f ≫ sN = sM := by
    have hh := (forgetFamily hNM hN T.tame h3N T.fine).base_structureMap
    rw [universalFamily_structureMap, universalFamily_structureMap] at hh
    exact hh
  change forgetMarkedBase T hNM hN h3N ≫ (T').inclusion ≫ sN = T.inclusion ≫ sM
  rw [← Category.assoc, forgetMarkedBase_over, Category.assoc, hs]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The marked base comparison intertwines the two determinant-one actions. -/
theorem forgetMarkedBase_equivariant
    (hsM : StabilizesComponent T.tame T.fine T.point)
    (hsN : StabilizesComponent hN h3N (T').point) (g : SL(2, ZMod M)) :
    componentMap T.tame T.fine T.point hsM g ≫ forgetMarkedBase T hNM hN h3N =
      forgetMarkedBase T hNM hN h3N ≫
        componentMap hN h3N (T').point hsN (Matrix.SpecialLinearGroup.map
          (ZMod.castHom hNM (ZMod N)) g) := by
  apply (cancel_mono (T').inclusion).mp
  simp only [Category.assoc, forgetMarkedBase_over, componentMap_over, componentMap_over_assoc,
    forgetMarkedBase_over_assoc, Matrix.SpecialLinearGroup.toGL_map, forgetLevel_equivariant]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The cartesian comparison intertwines change of marking on the pointed elliptic families. -/
theorem forgetMarkedFamily_equivariant
    (hsM : StabilizesComponent T.tame T.fine T.point)
    (hsN : StabilizesComponent hN h3N (T').point) (g : SL(2, ZMod M)) :
    componentFamilyMap T.tame T.fine T.point hsM g ≫ forgetMarkedFamily T hNM hN h3N =
      forgetMarkedFamily T hNM hN h3N ≫
        componentFamilyMap hN h3N (T').point hsN (Matrix.SpecialLinearGroup.map
          (ZMod.castHom hNM (ZMod N)) g) := by
  let g' := Matrix.SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g
  let q := forgetMarkedFamily T hNM hN h3N
  let u := forgetFamily hNM hN T.tame h3N T.fine
  let a := componentFamilyMap T.tame T.fine T.point hsM g
  let b := componentFamilyMap hN h3N (T').point hsN g'
  let a' := familyMap T.tame T.fine (Matrix.SpecialLinearGroup.toGL g)
  let b' := familyMap hN h3N (Matrix.SpecialLinearGroup.toGL g')
  have ha : a ≫ inclusionFamily T = inclusionFamily T ≫ a' :=
    componentFamilyMap_comp T.tame T.fine T.point hsM g
  have hb : b ≫ inclusionFamily (T') = inclusionFamily (T') ≫ b' :=
    componentFamilyMap_comp hN h3N (T').point hsN g'
  have hu : a' ≫ u = u ≫ b' := by
    change a' ≫ u = u ≫ familyMap hN h3N (Matrix.SpecialLinearGroup.toGL g')
    rw [show Matrix.SpecialLinearGroup.toGL g' = reduceGL hNM (Matrix.SpecialLinearGroup.toGL g)
      from Matrix.SpecialLinearGroup.toGL_map _ _]
    exact forgetFamily_equivariant hNM hN T.tame h3N T.fine _
  change a ≫ q = q ≫ b
  apply EllObj.hom_ext_of_comp (inclusionFamily (T'))
  · have hq : q ≫ inclusionFamily (T') = inclusionFamily T ≫ u :=
      forgetMarkedFamily_comp T hNM hN h3N
    rw [Category.assoc, Category.assoc, hq, hb, ← Category.assoc a (inclusionFamily T), ha,
      Category.assoc, hu, ← Category.assoc, ← hq, Category.assoc]
  · change a.base ≫ q.base = q.base ≫ b.base
    exact forgetMarkedBase_equivariant T hNM hN h3N hsM hsN g

#print axioms reduceMark_point
#print axioms forgetMarkedFamily_base
#print axioms finiteEtale_forgetMarkedBase
#print axioms surjective_forgetMarkedBase
#print axioms forgetMarkedBase_baseMap
#print axioms forgetMarkedBase_equivariant
#print axioms forgetMarkedFamily_equivariant

end
end IgusaAuxiliaryModuli
