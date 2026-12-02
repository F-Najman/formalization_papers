import DensityAbelianSubgroupReduction
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Positive-dimensional specializations of abelian translates

A group closure retains a positive-dimensional reduced identity component.
The reason is local at the identity section: a zero-dimensional identity
component would make the map quasi-finite at the special identity, hence at
the generic identity as well. Properness extends the translating section.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped Obj

namespace GonalityDensity

noncomputable section

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev sη := Spec.map (CommRingCat.ofHom (algebraMap R K))

private abbrev k₀ := IsLocalRing.ResidueField R

private abbrev s₀ := Spec.map (CommRingCat.ofHom (algebraMap R (k₀ (R := R))))

private theorem apply_section {X S : Scheme.{u}} {f : X ⟶ S} {σ : S ⟶ X}
    (hσ : σ ≫ f = 𝟙 S) (x : S) : f (σ x) = x := by
  rw [← Scheme.Hom.comp_apply, hσ]
  rfl

private theorem isClosed_singleton_section_asFiber {X S : Scheme.{u}} {f : X ⟶ S}
    [IsSeparated f] {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S) (x : S) :
    IsClosed ({f.asFiber (σ x)} : Set (f.fiber (f (σ x)))) := by
  have : IsClosedImmersion (σ ≫ f) := by rw [hσ]; infer_instance
  have hι : IsClosedImmersion σ := IsClosedImmersion.of_comp σ f
  convert σ.isClosedEmbedding.isClosed_range.preimage (f.fiberι (f (σ x))).continuous using 1
  ext y
  change y = f.asFiber (σ x) ↔ ∃ z, σ z = f.fiberι (f (σ x)) y
  constructor
  · rintro rfl
    exact ⟨x, (f.fiberι_asFiber (σ x)).symm⟩
  · rintro ⟨z, hz⟩
    have hz' : z = x := by
      calc
        z = f (σ z) := (apply_section hσ z).symm
        _ = f (f.fiberι (f (σ x)) y) := congrArg f hz
        _ = f (σ x) := (f.fiberHomeo (f (σ x)) y).property
        _ = x := apply_section hσ x
    apply (f.fiberι (f (σ x))).isEmbedding.injective
    rw [f.fiberι_asFiber, ← hz, hz']

private theorem quasiFiniteAt_of_open_singleton_in_fibre {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {z : X} {y : S} (hz : f z = y)
    (h : IsOpen ({⟨z, hz⟩} : Set (f ⁻¹' {y}))) : f.QuasiFiniteAt z := by
  subst y
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber, ← (f.fiberHomeo (f z)).isOpen_image]
  simpa only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem unit_baseChange_fst {S T : Scheme.{u}} (s : T ⟶ S) (G : Grp (Over S)) :
    let G' := ((Over.pullback s).mapGrp.obj G).X
    η[G'].left ≫ pullback.fst G.X.hom s = s ≫ η[G.X].left := by
  have he := GroupScheme.pullback_mapGrp_one_left_fst s G (𝟙_ (Over T))
  rw [Over.tensorUnit_hom] at he
  exact he.trans (Category.id_comp _)

section Closure

variable (G : Grp (Over (Spec (.of R)))) (A : Grp (Over (Spec (.of K))))
variable (i : A ⟶ (Over.pullback (sη (R := R) (K := K))).mapGrp.obj G)
variable [IsClosedImmersion i.hom.hom.left] [IsProper G.X.hom]
variable [ConnectedSpace A.X.left] [Nontrivial A.X.left]
variable [PerfectField (k₀ (R := R))]

set_option backward.isDefEq.respectTransparency false in
/-- The reduced identity component of the special fibre is positive-dimensional
as soon as the generic subgroup is connected and nontrivial. Its inclusion
into the ambient special fibre is a closed immersion. -/
theorem exists_positiveDimensional_abelian_specialSubgroupClosure :
    let P := specialSubgroupClosure G A i (s₀ (R := R))
    let Pᵣ := GroupScheme.reduced P
    ∃ (B : AbelianVariety (k₀ (R := R))) (j : B.toOver ⟶ Pᵣ.X),
      0 < B.dim ∧ IsMonHom j ∧ IsClosedImmersion j.left ∧
      Set.range j.left = connectedComponent (evaluateSection η[Pᵣ.X]) ∧
      IsClosedImmersion (j ≫ GroupScheme.reducedOverι P ≫
        (specialSubgroupClosureHom G A i (s₀ (R := R))).hom.hom).left := by
  dsimp only
  let H := genericSubgroupClosure G A i
  let f := H.hom
  let P := specialSubgroupClosure G A i (s₀ (R := R))
  let Pᵣ := GroupScheme.reduced P
  obtain ⟨B, j, hMon, hClosed, hRange, hImm⟩ :=
    exists_abelian_specialSubgroupClosure G A i (s₀ (R := R))
  have hdim : 0 ≤ B.dim := by
    let x := evaluateSection η[B.toOver]
    have : Nonempty (IrreducibleCloseds B.toScheme) :=
      ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  refine ⟨B, j, lt_of_le_of_ne hdim (fun hzero ↦ ?_), hMon, hClosed, hRange, hImm⟩
  let zᵣ := evaluateSection η[Pᵣ.X]
  let z₀ := evaluateSection η[P.X]
  have hIso : IsIso B.toOver.hom := (AbelianVariety.isIso_toOver_hom_iff B).2 hzero.symm
  have hSub : Subsingleton B.toOver.left :=
    B.toOver.hom.homeomorph.toEquiv.subsingleton
  have hconn : connectedComponent zᵣ = ({zᵣ} : Set Pᵣ.X.left) := by
    obtain ⟨b, hb⟩ := hRange.symm ▸ (mem_connectedComponent : zᵣ ∈ connectedComponent zᵣ)
    rw [← hRange]
    exact Set.range_eq_singleton (fun y ↦ (congrArg j.left (Subsingleton.elim y b)).trans hb)
  have hP : IsProper P.X.hom := inferInstanceAs (IsProper (pullback.snd H.hom (s₀ (R := R))))
  have hL : LocallyOfFiniteType P.X.hom := inferInstance
  have hN : IsLocallyNoetherian Pᵣ.X.left := LocallyOfFiniteType.isLocallyNoetherian Pᵣ.X.hom
  have hLC : LocallyConnectedSpace Pᵣ.X.left := inferInstance
  have hOpenRed : IsOpen ({zᵣ} : Set Pᵣ.X.left) := hconn ▸ isOpen_connectedComponent
  let g := GroupScheme.reducedOverι P
  have hu : g.left zᵣ = z₀ := by
    change evaluateSection (η[Pᵣ.X] ≫ g) = evaluateSection η[P.X]
    rw [IsMonHom.one_hom]
  have hOpenSpec : IsOpen ({z₀} : Set P.X.left) := by
    have h : IsUniversalHomeomorphism g.left := inferInstance
    simpa only [Set.image_singleton, hu] using
      (IsUniversalHomeomorphism.isHomeomorph g.left).isOpenMap _ hOpenRed
  let σ : Spec (.of R) ⟶ H.left := η[H].left
  have hσ : σ ≫ f = 𝟙 _ := Over.w η[H]
  let c := IsLocalRing.closedPoint R
  let b := genericPoint (Spec (CommRingCat.of R))
  let specialHomeo := specialFiberHomeomorph R f
  have hz : (specialHomeo z₀ : H.left) = σ c := by
    rw [coe_specialFiberHomeomorph_apply]
    have hproj := unit_baseChange_fst (s₀ (R := R)) (Grp.mk H)
    have he := congrArg (fun g : Spec (.of (k₀ (R := R))) ⟶ H.left ↦
      g (IsLocalRing.closedPoint (k₀ (R := R)))) hproj
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
    have hc : s₀ (R := R) (IsLocalRing.closedPoint (k₀ (R := R))) = c := by
      change PrimeSpectrum.comap (algebraMap R (k₀ (R := R))) _ = _
      rw [IsLocalRing.ResidueField.algebraMap_eq]
      exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    exact he.trans (congrArg σ hc)
  have hf : LocallyOfFiniteType f := inferInstance
  have hQ : f.QuasiFiniteAt (σ c) := quasiFiniteAt_of_open_singleton_in_fibre f
    (apply_section hσ c) (by
      have h := specialHomeo.isOpenMap _ hOpenSpec
      rw [Set.image_singleton, show specialHomeo z₀ = ⟨σ c, apply_section hσ c⟩ from
        Subtype.ext hz] at h
      exact h)
  have hbQ : f.QuasiFiniteAt (σ b) :=
    ((IsLocalRing.specializes_closedPoint b).map σ.continuous).mem_open
      f.isOpen_quasiFiniteAt hQ
  have hF : f (σ b) = b := apply_section hσ b
  let M := Model.closure (R := R) (K := K) i.hom.hom.left (Over.w i.hom.hom)
  let e : A.X.left ≅ f.fiber b :=
    (asIso M.genericFiberIso.inv.left) ≪≫ genericFiberIsoFiberGenericPoint (R := CommRingCat.of R) (K := K) f
  have hc₁ : ConnectedSpace ↥(f.fiber b) := e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hn₁ : Nontrivial ↥(f.fiber b) := e.hom.homeomorph.injective.nontrivial
  have hc₂ : ConnectedSpace ↥(f.fiber (f (σ b))) := by rw [hF]; exact hc₁
  have hn₂ : Nontrivial ↥(f.fiber (f (σ b))) := by rw [hF]; exact hn₁
  let x := f.asFiber (σ b)
  have hClopen : IsClopen ({x} : Set (f.fiber (f (σ b)))) :=
    ⟨isClosed_singleton_section_asFiber hσ b, Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hbQ⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have hyx : y ∈ ({x} : Set (f.fiber (f (σ b)))) := by
    rw [hClopen.eq_univ (Set.singleton_nonempty x)]
    trivial
  exact hy hyx

end Closure

/-- Properness extends the generic translating section uniquely over a DVR. -/
theorem existsUnique_section_extension_over_dvr {P : Scheme.{u}}
    (p : P ⟶ Spec (.of R)) [IsProper p] (a : Spec (.of K) ⟶ P)
    (ha : a ≫ p = sη (R := R) (K := K)) :
    ∃! b : Spec (.of R) ⟶ P,
      sη (R := R) (K := K) ≫ b = a ∧ b ≫ p = 𝟙 _ := by
  let sq : ValuativeCommSq p :=
    { R := R
      K := K
      i₁ := a
      i₂ := 𝟙 _
      commSq := ⟨by simpa only [Category.comp_id] using ha⟩ }
  have hp : ValuativeCriterion p := by
    have h : IsProper p := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨hLift⟩ := hp sq
  refine ⟨hLift.default.l, ⟨hLift.default.fac_left, hLift.default.fac_right⟩, ?_⟩
  rintro b ⟨h₁, h₂⟩
  let lift : sq.commSq.LiftStruct := ⟨b, h₁, h₂⟩
  exact congrArg CommSq.LiftStruct.l (hLift.uniq lift)

end

end GonalityDensity

#print axioms GonalityDensity.exists_positiveDimensional_abelian_specialSubgroupClosure
#print axioms GonalityDensity.existsUnique_section_extension_over_dvr
