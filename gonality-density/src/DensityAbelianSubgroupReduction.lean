import DensityMordellLangSubgroup
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Closure
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.FlatDescent
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Specialization of closed subgroups of a proper group scheme

The schematic closure of a generic closed subgroup over a discrete valuation ring
is flat, and the group operations preserve the closure. The reduced identity
component of its special fibre gives a closed abelian subgroup of the special fibre
of the ambient group scheme.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem mul_baseChange_over_fst {S T : Scheme.{u}}
    (s : T ⟶ S) (G : Grp (Over S)) :
    let G' := ((Over.pullback s).mapGrp.obj G).X
    let g := pullback.fst G.X.hom s
    μ[G'].left ≫ g = pullback.map G'.hom G'.hom G.X.hom G.X.hom g g s
      (pullback.condition (f := G.X.hom) (g := s)).symm
      (pullback.condition (f := G.X.hom) (g := s)).symm ≫ μ[G.X].left := by
  dsimp only
  let G' := ((Over.pullback s).mapGrp.obj G).X
  let g : G'.left ⟶ G.X.left := pullback.fst G.X.hom s
  have hprod : fst G' G' * snd G' G' = μ[G'] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  rw [← hprod, GroupScheme.pullback_mapGrp_mul_left_fst]
  rfl

private theorem genericClosedImage_isSubgroup {S : Scheme.{u}}
    {G A : Grp (Over S)} (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left] :
    let D := i.hom.hom.left.ker
    let B := Over.mk (D.subschemeι ≫ G.X.hom)
    ∃ _ : GrpObj B, IsMonHom (Over.homMk D.subschemeι : B ⟶ G.X) := by
  let f := i.hom.hom
  let D := f.left.ker
  let B := Over.mk (D.subschemeι ≫ G.X.hom)
  let inc : B ⟶ G.X := Over.homMk D.subschemeι
  let e : A.X ≅ B := Over.isoMk (asIso f.left.toImage) (by
    change f.left.toImage ≫ D.subschemeι ≫ G.X.hom = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Over.w])
  have hfac : e.hom ≫ inc = f := Over.OverMorphism.ext (Scheme.Hom.toImage_imageι _)
  let hB : GrpObj B := GrpObj.ofIso e
  refine ⟨hB, ?_⟩
  let : GrpObj B := hB
  have heHom : IsMonHom e.hom := inferInstance
  have he : IsMonHom e.inv := inferInstance
  have hi : IsMonHom f := inferInstance
  have heq : inc = e.inv ≫ f := by rw [← hfac, Iso.inv_hom_id_assoc]
  change IsMonHom inc
  rw [heq]
  infer_instance

section DVR

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev sη := Spec.map (CommRingCat.ofHom (algebraMap R K))

variable (G : Grp (Over (Spec (.of R)))) (A : Grp (Over (Spec (.of K))))
variable (i : A ⟶ (Over.pullback (sη (R := R) (K := K))).mapGrp.obj G)
variable [IsClosedImmersion i.hom.hom.left]

private abbrev genericInclusion : A.X.left ⟶ G.X.left :=
  i.hom.hom.left ≫ genericFiberι R K G.X.hom

private instance genericInclusion_quasiCompact : QuasiCompact (genericInclusion G A i) := by
  have : QuasiCompact (sη (R := R) (K := K)) := inferInstanceAs
    (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  have hg : QuasiCompact (genericFiberι R K G.X.hom) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_genericFiber R K G.X.hom).flip inferInstance
  have hi : QuasiCompact i.hom.hom.left := inferInstance
  exact @quasiCompact_comp _ _ _ i.hom.hom.left (genericFiberι R K G.X.hom) hi hg

/-- The closed scheme underlying the schematic closure of a generic subgroup. -/
abbrev genericSubgroupClosure : Over (Spec (.of R)) :=
  Over.mk ((genericInclusion G A i).imageι ≫ G.X.hom)

/-- The inclusion of the flat schematic closure into the ambient group scheme. -/
abbrev genericSubgroupClosureι : genericSubgroupClosure G A i ⟶ G.X :=
  Over.homMk (genericInclusion G A i).imageι

set_option backward.isDefEq.respectTransparency false in
instance genericSubgroupClosure_flat : Flat (genericSubgroupClosure G A i).hom :=
  Scheme.Hom.flat_imageι_comp (genericInclusion G A i) G.X.hom A.X.hom (by
    rw [genericInclusion, Category.assoc, genericFiberι_toBase, ← Category.assoc]
    exact congrArg (· ≫ sη (R := R) (K := K)) (Over.w i.hom.hom))

instance genericSubgroupClosure_proper [IsProper G.X.hom] :
    IsProper (genericSubgroupClosure G A i).hom :=
  inferInstanceAs (IsProper ((genericInclusion G A i).imageι ≫ G.X.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The schematic closure of a generic closed subgroup over a DVR is a closed
subgroup over the DVR, including the scheme structure of the special fibre. -/
theorem genericSubgroupClosure_isSubgroup :
    ∃ _ : GrpObj (genericSubgroupClosure G A i), IsMonHom (genericSubgroupClosureι G A i) := by
  let s := sη (R := R) (K := K)
  let GP := ((Over.pullback s).mapGrp.obj G).X
  let g : GP.left ⟶ G.X.left := genericFiberι R K G.X.hom
  let D := (genericInclusion G A i).ker
  have h1 : IsOpenImmersion g := isOpenImmersion_genericFiberι R K G.X.hom
  have hMono : Mono g := inferInstance
  have hcomap : D.comap g = i.hom.hom.left.ker := by
    have hpb : IsPullback (𝟙 A.X.left) i.hom.hom.left (genericInclusion G A i) g :=
      IsPullback.of_horiz_isIso_mono ⟨by simp [genericInclusion, g]⟩
    have hk := (genericInclusion G A i).ker_eq_comap_of_isPullback_of_flat hpb
    exact hk.symm
  have hGeneric : ∃ _ : GrpObj (Over.mk ((D.comap g).subschemeι ≫ GP.hom)),
      IsMonHom (Over.homMk (D.comap g).subschemeι :
        Over.mk ((D.comap g).subschemeι ≫ GP.hom) ⟶ GP) := by
    rw [hcomap]
    exact genericClosedImage_isSubgroup i
  have hg : g ≫ G.X.hom = GP.hom ≫ s := genericFiberι_toBase R K G.X.hom
  have hμ := mul_baseChange_over_fst s G
  obtain ⟨he, hm, hj⟩ := (GroupScheme.exists_grpObj_isMonHom_comap_iff_le (G' := GP) (g := g) hg hμ D).mp hGeneric
  have hD := D.isPullback_subschemeMap_comap G.X.hom (isPullback_genericFiber R K G.X.hom)
  have hFlat : Flat (D.subschemeι ≫ G.X.hom) := genericSubgroupClosure_flat G A i
  have hs : IsSchemeTheoreticallyDominant s := by
    change IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    rw [isSchemeTheoreticallyDominant_SpecMap_iff, CommRingCat.hom_ofHom]
    exact IsFractionRing.injective R K
  have hρ : IsSchemeTheoreticallyDominant (Scheme.IdealSheafData.subschemeMap
      (D.comap g) D g (D.le_map_comap g)) := IsSchemeTheoreticallyDominant.of_isPullback hD.flip
  have hπ : IsSchemeTheoreticallyDominant (pullback.map _ _ _ _ _ _ s
      (D.comap_subschemeι_comp_comp hg) (D.comap_subschemeι_comp_comp hg)) :=
    IsSchemeTheoreticallyDominant.of_isPullback (hD.flip.pullback_map hD.flip)
  apply (GroupScheme.exists_grpObj_isMonHom_iff_le D).2
  exact ⟨by simpa only [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant] using he,
    by simpa only [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant] using hm,
    by simpa only [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant] using hj⟩

noncomputable instance genericSubgroupClosure_grpObj : GrpObj (genericSubgroupClosure G A i) :=
  (genericSubgroupClosure_isSubgroup G A i).choose

instance genericSubgroupClosureι_isMonHom : IsMonHom (genericSubgroupClosureι G A i) :=
  (genericSubgroupClosure_isSubgroup G A i).choose_spec

/-- The inclusion of the closed group scheme extending the generic subgroup. -/
abbrev genericSubgroupClosureHom : Grp.mk (genericSubgroupClosure G A i) ⟶ G :=
  Grp.ofHom (genericSubgroupClosureι G A i)

variable {k : Type u} [Field k] [PerfectField k] (s : Spec (.of k) ⟶ Spec (.of R))

/-- The actual special fibre of the flat schematic closure, with its group structure. -/
abbrev specialSubgroupClosure :=
  (Over.pullback s).mapGrp.obj (Grp.mk (genericSubgroupClosure G A i))

/-- The inclusion into the special fibre of the ambient group. -/
abbrev specialSubgroupClosureHom :
    specialSubgroupClosure G A i s ⟶ (Over.pullback s).mapGrp.obj G :=
  (Over.pullback s).mapGrp.map (genericSubgroupClosureHom G A i)

instance specialSubgroupClosureHom_isClosedImmersion :
    IsClosedImmersion (specialSubgroupClosureHom G A i s).hom.hom.left := by
  have h : IsClosedImmersion (genericSubgroupClosureι G A i).left :=
    inferInstanceAs (IsClosedImmersion (genericInclusion G A i).imageι)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Over.isPullback_pullback_map_left s (genericSubgroupClosureι G A i)).flip h

set_option backward.isDefEq.respectTransparency false in
/-- The reduced identity component of the special fibre of the closure is an
abelian variety and is a closed subgroup of the ambient special fibre. -/
theorem exists_abelian_specialSubgroupClosure [IsProper G.X.hom] :
    let P := specialSubgroupClosure G A i s
    let Pᵣ := GroupScheme.reduced P
    ∃ (B : AbelianVariety k) (j : B.toOver ⟶ Pᵣ.X),
      IsMonHom j ∧ IsClosedImmersion j.left ∧
      Set.range j.left = connectedComponent (evaluateSection η[Pᵣ.X]) ∧
      IsClosedImmersion (j ≫ GroupScheme.reducedOverι P ≫
        (specialSubgroupClosureHom G A i s).hom.hom).left := by
  dsimp only
  let H := genericSubgroupClosure G A i
  let P := specialSubgroupClosure G A i s
  let Pᵣ := GroupScheme.reduced P
  have hP : IsProper P.X.hom := inferInstanceAs (IsProper (pullback.snd H.hom s))
  have : LocallyOfFiniteType P.X.hom := inferInstance
  have : IsProper Pᵣ.X.hom := inferInstanceAs
    (IsProper ((GroupScheme.reducedOverι P).left ≫ P.X.hom))
  have : Smooth Pᵣ.X.hom := inferInstance
  have : IsLocallyNoetherian Pᵣ.X.left := LocallyOfFiniteType.isLocallyNoetherian Pᵣ.X.hom
  have : LocallyConnectedSpace Pᵣ.X.left := inferInstance
  obtain ⟨B, j, hMon, hClosed, hRange⟩ := exists_abelian_identity_component Pᵣ.X
  refine ⟨B, j, hMon, hClosed, hRange, ?_⟩
  exact inferInstanceAs (IsClosedImmersion (j.left ≫ (GroupScheme.reducedOverι P).left ≫
    (specialSubgroupClosureHom G A i s).hom.hom.left))

end DVR

end

end GonalityDensity

#print axioms GonalityDensity.genericSubgroupClosure_isSubgroup

#print axioms GonalityDensity.exists_abelian_specialSubgroupClosure
