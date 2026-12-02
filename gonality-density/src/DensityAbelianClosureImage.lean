import DensityAbelianTranslateSpecialization
import DensityAbelSpecializationImmersion
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-! # The translated closure and the closed special Abel lift -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u
set_option autoImplicit false
set_option maxRecDepth 3072

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField (IsLocalRing.ResidueField R)]

local notation "S" => Spec (CommRingCat.of R)
local notation "Sη" => Spec (CommRingCat.of K)
local notation "κ" => IsLocalRing.ResidueField R
local notation "S₀" => Spec (CommRingCat.of κ)
local notation "sη" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))

variable (G : Grp (Over (Spec (.of R)))) (A : Grp (Over (Spec (.of K))))
    (i : A ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj G)
    [IsClosedImmersion i.hom.hom.left]

local notation "ClosureOverDVR" => genericSubgroupClosure G A i

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive-dimensional reduced abelian subgroup of the closed fibre
is already closed inside the special fibre of the schematic closure. -/
theorem exists_closed_abelian_in_specialSubgroupClosure [IsProper G.X.hom]
    [ConnectedSpace A.X.left] [Nontrivial A.X.left] :
    ∃ (B : AbelianVariety κ) (v : B.toOver ⟶ (Over.pullback s₀).obj ClosureOverDVR),
      0 < B.dim ∧ IsClosedImmersion v.left := by
  let P := specialSubgroupClosure G A i s₀
  obtain ⟨B, t, hd, _, ht, _, _⟩ :=
    exists_positiveDimensional_abelian_specialSubgroupClosure G A i
  let v : B.toOver ⟶ (Over.pullback s₀).obj ClosureOverDVR := t ≫ GroupScheme.reducedOverι P
  have hr : IsClosedImmersion (GroupScheme.reducedOverι P).left := by
    rw [GroupScheme.reducedOverι_left]
    infer_instance
  have hv : IsClosedImmersion (t.left ≫ (GroupScheme.reducedOverι P).left) :=
    MorphismProperty.comp_mem (@IsClosedImmersion) _ _ ht hr
  exact ⟨B, v, hd, hv⟩

/-- The generic subgroup maps densely into its schematic closure. -/
abbrev abelianGenericToClosure : A.X.left ⟶ (genericSubgroupClosure G A i).left :=
  (i.hom.hom.left ≫ genericFiberι R K G.X.hom).toImage

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [PerfectField (IsLocalRing.ResidueField R)] in
theorem denseRange_abelianGenericToClosure :
    DenseRange (abelianGenericToClosure G A i) :=
  (abelianGenericToClosure G A i).denseRange

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
  [PerfectField (IsLocalRing.ResidueField R)] [IsClosedImmersion i.hom.hom.left] in
theorem abelianGenericToClosure_comp_left {P : Over S}
    (u : G.X ⟶ P) (t : P ⟶ P) :
    abelianGenericToClosure G A i ≫ (genericSubgroupClosureι G A i ≫ u ≫ t).left =
      i.hom.hom.left ≫ genericFiberι R K G.X.hom ≫ u.left ≫ t.left := by
  change (i.hom.hom.left ≫ genericFiberι R K G.X.hom).toImage ≫
    (i.hom.hom.left ≫ genericFiberι R K G.X.hom).imageι ≫ u.left ≫ t.left = _
  rw [Scheme.Hom.toImage_imageι_assoc]
  exact Category.assoc _ _ _

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A translated closed generic subgroup contained in a proper image yields a
closed special lift to that image whenever the special image map is closed. -/
theorem exists_closed_specialLift_of_translated_generic_subgroup [IsProper G.X.hom]
    [ConnectedSpace A.X.left] [Nontrivial A.X.left]
    {P H : Over S} (u : G.X ⟶ P) [IsClosedImmersion u.left] (t : P ≅ P)
    (β : H ⟶ P) [IsProper β.left] [IsClosedImmersion ((Over.pullback s₀).map β).left]
    (hgen : Set.range (i.hom.hom.left ≫ genericFiberι R K G.X.hom ≫ u.left ≫ t.hom.left) ⊆
      Set.range β.left) :
    ∃ (B : AbelianVariety κ) (w : B.toOver ⟶ (Over.pullback s₀).obj H),
      0 < B.dim ∧ IsClosedImmersion (w ≫ (Over.pullback s₀).map β).left := by
  obtain ⟨B, v, hDim, hClosed⟩ := exists_closed_abelian_in_specialSubgroupClosure G A i
  let a : ClosureOverDVR ⟶ P := genericSubgroupClosureι G A i ≫ u ≫ t.hom
  have ha : IsClosedImmersion a.left := inferInstanceAs (IsClosedImmersion
    ((i.hom.hom.left ≫ genericFiberι R K G.X.hom).imageι ≫ u.left ≫ t.hom.left))
  have hImage : Set.range (abelianGenericToClosure G A i ≫ a.left) ⊆ Set.range β.left := by
    rw [abelianGenericToClosure_comp_left]
    exact hgen
  let : IsReduced B.toOver.left := inferInstanceAs (IsReduced B.toScheme)
  obtain ⟨w, _, h⟩ := exists_closedAbelLift_of_dense_proper_image s₀ a β
    (abelianGenericToClosure G A i) (denseRange_abelianGenericToClosure G A i) v hImage
  exact ⟨B, w, hDim, h⟩

#print axioms exists_closed_abelian_in_specialSubgroupClosure
#print axioms abelianGenericToClosure_comp_left
#print axioms exists_closed_specialLift_of_translated_generic_subgroup

end
end GonalityDensity
