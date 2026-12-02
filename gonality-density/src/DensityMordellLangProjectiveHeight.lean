import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.HomogeneousCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.Northcott
import Mathlib.NumberTheory.Height.NumberField

/-!
# Projective logarithmic height on actual rational sections

The projectivization of the vector space of coordinates is identified with
the rational sections of the projective scheme. Thus the absolute logarithmic
height and Northcott finiteness apply directly to scheme points and to closed
subschemes.
-/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open TauCeti TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

variable (K ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]

local notation "R" => _root_.SymmetricAlgebra K (ι → K)
local notation "𝒢" => homogeneousSubmodule K (ι → K)
local notation "P" => Proj 𝒢
local notation "B" => Spec (CommRingCat.of K)

/-- Sections of a scheme over a field, with the structure map made explicit. -/
abbrev FieldSection {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) :=
  {p : Spec (CommRingCat.of K) ⟶ X // p ≫ f = 𝟙 _}

private abbrev vectorGlobals (v : ι → K) : R →+* Γ(B, ⊤) :=
  (Scheme.ΓSpecIso (.of K)).inv.hom.comp (projEval v : R →+* K)

private def vectorProjMap (v : ι → K) (hv : v ≠ 0) : B ⟶ P :=
  Proj.fromOfGlobalSections 𝒢 (vectorGlobals K ι v)
    (map_irrelevant_comp_projEval_eq_top _ hv)

/-- The standard affine chart of the projective scheme. -/
abbrev coordChart (j : ι) :
    Spec (CommRingCat.of (Away 𝒢 (projCoord K j))) ⟶ P :=
  Proj.awayι 𝒢 (projCoord K j) (projCoord_mem j) one_pos

/-- The regular coordinate ratio on the standard affine chart. -/
def projRatio (j i : ι) : Away 𝒢 (projCoord K j) :=
  Away.mk 𝒢 (projCoord_mem j) 1 (projCoord K i)
    (by simpa only [smul_eq_mul, mul_one] using projCoord_mem (K := K) i)

set_option backward.isDefEq.respectTransparency false in
theorem adjoin_range_projRatio_eq_top (j : ι) :
    Algebra.adjoin K (Set.range (projRatio K ι j)) = ⊤ := by
  let A := Away 𝒢 (projCoord K j)
  let S : Subalgebra K A := Algebra.adjoin K (Set.range (projRatio K ι j))
  let b := Pi.basisFun K ι
  let φ : Away 𝒢 (_root_.SymmetricAlgebra.ι K (ι → K) (Pi.single j 1)) →ₐ[K] A :=
    AlgHom.id K A
  let v : (ι → K) →ₗ[K] A := φ.chartFunctional
  have hv (i : ι) : v (b i) = projRatio K ι j i := by
    rw [show v = φ.chartFunctional from rfl, AlgHom.chartFunctional_apply]
    simp only [b, Pi.basisFun_apply, φ, projRatio, projCoord_def]
    rfl
  let w : (ι → K) →ₗ[K] S := b.constr K fun i =>
    ⟨projRatio K ι j i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hw : S.val.toLinearMap ∘ₗ w = v := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, hv]
    rfl
  have hLift : _root_.SymmetricAlgebra.lift v =
      S.val.comp (_root_.SymmetricAlgebra.lift w) := by
    apply _root_.SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro a
    change _root_.SymmetricAlgebra.lift v (_root_.SymmetricAlgebra.ι K (ι → K) a) =
      S.val (_root_.SymmetricAlgebra.lift w (_root_.SymmetricAlgebra.ι K (ι → K) a))
    simpa only [_root_.SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply] using DFunLike.congr_fun hw.symm a
  apply top_unique
  intro z _
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒢 (projCoord_mem j) z
  have ha' : a ∈ 𝒢 n := by simpa only [smul_eq_mul, mul_one] using ha
  have hz := φ.apply_awayMk_eq_lift_chartFunctional ha'
  change Away.mk 𝒢 (projCoord_mem j) n a _ = _root_.SymmetricAlgebra.lift v a at hz
  rw [hz, hLift]
  exact (_root_.SymmetricAlgebra.lift w a).property

private theorem vectorProjMap_chart (v : ι → K) (hv : v ≠ 0) {j : ι} (hj : v j ≠ 0) :
    vectorProjMap K ι v hv =
      Spec.map (CommRingCat.ofHom (projChartEval v hj).toRingHom) ≫ coordChart K ι j := by
  exact Proj.fromOfGlobalSections_Spec_eq_awayLift (projEval v : R →+* K)
    (map_irrelevant_projEval_eq_top hj) one_pos (projCoord_mem j)
    (show IsUnit (projEval v (projCoord K j)) by simpa using isUnit_iff_ne_zero.mpr hj)

set_option backward.isDefEq.respectTransparency false in
private theorem vectorProjMap_over (v : ι → K) (hv : v ≠ 0) :
    vectorProjMap K ι v hv ≫ projToSpec K (ι → K) = 𝟙 B := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  rw [vectorProjMap_chart K ι v hv hj, Category.assoc, awayι_projCoord_projToSpec,
    Spec.algebraMap, ← Spec.map_comp]
  apply Spec.map_eq_id.mpr
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact (projChartEval v hj).commutes z

/-- The rational section given by a nonzero homogeneous coordinate vector. -/
def fieldSectionOfVector (v : ι → K) (hv : v ≠ 0) :
    FieldSection (projToSpec K (ι → K)) :=
  ⟨vectorProjMap K ι v hv, vectorProjMap_over K ι v hv⟩

private theorem fieldSectionOfVector_smul (v : ι → K) (hv : v ≠ 0)
    (a : K) (ha : a ≠ 0) (hav : a • v ≠ 0) :
    fieldSectionOfVector K ι (a • v) hav = fieldSectionOfVector K ι v hv := by
  apply Subtype.ext
  exact ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒢
    (vectorGlobals K ι v) (vectorGlobals K ι (a • v))
    ((Units.mk0 a ha).map (Scheme.ΓSpecIso (.of K)).inv.hom)
    (fun n b hb => by
      change ((Scheme.ΓSpecIso (.of K)).inv.hom) (projEval (a • v) b) =
        (((Scheme.ΓSpecIso (.of K)).inv.hom) a) ^ n *
          ((Scheme.ΓSpecIso (.of K)).inv.hom) (projEval v b)
      rw [projEval_smul_of_mem a v hb, map_mul, map_pow])
    (map_irrelevant_comp_projEval_eq_top _ hv)

private theorem vectorProjMap_mem_basicOpen_iff (v : ι → K) (hv : v ≠ 0) (j : ι) :
    vectorProjMap K ι v hv (IsLocalRing.closedPoint K) ∈ Proj.basicOpen 𝒢 (projCoord K j) ↔
      v j ≠ 0 := by
  change IsLocalRing.closedPoint K ∈
    (vectorProjMap K ι v hv ⁻¹ᵁ Proj.basicOpen 𝒢 (projCoord K j)) ↔ v j ≠ 0
  rw [vectorProjMap, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (projCoord_mem j)]
  have h : vectorGlobals K ι v (projCoord K j) = (Scheme.ΓSpecIso (.of K)).inv.hom (v j) := by
    simp [vectorGlobals]
  rw [h]
  by_cases hj : v j = 0
  · simp only [hj, map_zero, Scheme.basicOpen_zero, ne_eq, not_true_eq_false, iff_false]
    change ¬ False
    exact not_false
  · rw [Scheme.basicOpen_of_isUnit B ((isUnit_iff_ne_zero.mpr hj).map
      (Scheme.ΓSpecIso (.of K)).inv.hom)]
    change ((IsLocalRing.closedPoint K : B) ∈ (⊤ : (B).Opens)) ↔ v j ≠ 0
    exact ⟨fun _ => hj, fun _ => Set.mem_univ _⟩

/-- Every rational section of projective space is given by a nonzero homogeneous vector. -/
theorem fieldSectionOfVector_surjective :
    Function.Surjective (fun v : {v : ι → K // v ≠ 0} =>
      fieldSectionOfVector K ι v.1 v.2) := by
  intro p
  let x := p.val (IsLocalRing.closedPoint K)
  have hCover : ⨆ j : ι, Proj.basicOpen 𝒢 (projCoord K j) = ⊤ := by
    simpa only [projCoord_def, Pi.basisFun_apply] using
      iSup_basicOpen_ι_eq_top K (ι → K) (Pi.basisFun K ι)
        (Module.Basis.span_eq (Pi.basisFun K ι))
  obtain ⟨j, hj⟩ : ∃ j : ι, x ∈ Proj.basicOpen 𝒢 (projCoord K j) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [hCover]
    exact Set.mem_univ _
  let A := Away 𝒢 (projCoord K j)
  let e : Spec (CommRingCat.of A) ⟶ P := coordChart K ι j
  have hRange : Set.range p.val ⊆ Set.range e := by
    change Set.range p.val ⊆ (e.opensRange : Set P)
    rw [Proj.opensRange_awayι]
    rintro _ ⟨q, rfl⟩
    have hq : q = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rw [hq]
    exact hj
  let l := IsOpenImmersion.lift e p.val hRange
  have hl : l ≫ e = p.val := IsOpenImmersion.lift_fac e p.val hRange
  let f : CommRingCat.of A ⟶ .of K := Spec.preimage l
  have hf : Spec.map f ≫ e = p.val := (congrArg (· ≫ e) (Spec.map_preimage l)).trans hl
  have hAlg : (CommRingCat.ofHom (algebraMap K A)) ≫ f = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_eq_id.mp
    rw [Spec.map_comp]
    have h := congrArg (· ≫ projToSpec K (ι → K)) hf
    rw [Category.assoc, awayι_projCoord_projToSpec, p.property] at h
    exact h
  let fAlg : A →ₐ[K] K :=
    { f.hom with
      commutes' := fun z => congrArg (fun q : CommRingCat.of K ⟶ .of K => q.hom z) hAlg }
  obtain ⟨v, hvj, _, hv⟩ := exists_eq_projChartEval j fAlg
  have hv₀ : v ≠ 0 := fun h => hvj (congrFun h j)
  refine ⟨⟨v, hv₀⟩, Subtype.ext ?_⟩
  change vectorProjMap K ι v hv₀ = p.val
  rw [vectorProjMap_chart K ι v hv₀ hvj]
  have hEval : CommRingCat.ofHom (projChartEval v hvj).toRingHom = f :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom hv.symm)
  rw [hEval]
  exact hf

private theorem vectorProjMap_equal_implies_unit_multiple
    (v w : ι → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : vectorProjMap K ι v hv = vectorProjMap K ι w hw) :
    ∃ c : Kˣ, c • v = w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hwj : w j ≠ 0 := (vectorProjMap_mem_basicOpen_iff K ι w hw j).mp
    (h ▸ (vectorProjMap_mem_basicOpen_iff K ι v hv j).mpr hj)
  rw [vectorProjMap_chart K ι v hv hj, vectorProjMap_chart K ι w hw hwj] at h
  obtain ⟨c, hc⟩ := (Proj.SpecMap_awayLift_awayι_eq_iff (𝒜 := 𝒢)
    (projEval v : R →+* K) (projEval w : R →+* K) (projCoord_mem j)
    (by simpa using isUnit_iff_ne_zero.mpr hj) (by simpa using isUnit_iff_ne_zero.mpr hwj)).mp h
  refine ⟨c, funext fun k => ?_⟩
  have h₁ := hc 1 (projCoord K k) (projCoord_mem k)
  change projEval w (projCoord K k) = (c : K) ^ 1 * projEval v (projCoord K k) at h₁
  simpa only [projEval_projCoord, pow_one, Pi.smul_apply, Units.smul_def, smul_eq_mul] using h₁.symm

/-- The actual rational sections of projective space are the lines in its coordinate space. -/
def fieldSectionProjectivizationEquiv :
    Projectivization K (ι → K) ≃ FieldSection (projToSpec K (ι → K)) := by
  let f : Projectivization K (ι → K) → FieldSection (projToSpec K (ι → K)) :=
    Projectivization.lift (fun v => fieldSectionOfVector K ι v.1 v.2) (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ a (h : v = a • w)
      subst v
      have ha : a ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
      exact fieldSectionOfVector_smul K ι w hw a ha hv)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    rw [← Projectivization.mk_rep v, ← Projectivization.mk_rep w] at h ⊢
    change fieldSectionOfVector K ι v.rep v.rep_ne_zero =
      fieldSectionOfVector K ι w.rep w.rep_ne_zero at h
    obtain ⟨c, hc⟩ := vectorProjMap_equal_implies_unit_multiple K ι v.rep w.rep
      v.rep_ne_zero w.rep_ne_zero (congrArg Subtype.val h)
    exact ((Projectivization.mk_eq_mk_iff K w.rep v.rep w.rep_ne_zero v.rep_ne_zero).mpr
      ⟨c, hc⟩).symm
  · intro p
    obtain ⟨⟨v, hv⟩, hp⟩ := fieldSectionOfVector_surjective K ι p
    exact ⟨Projectivization.mk K v hv, hp⟩

variable [Height.AdmissibleAbsValues K]

/-- The logarithmic projective height of an actual rational section. -/
def projectiveSectionLogHeight (p : FieldSection (projToSpec K (ι → K))) : ℝ :=
  Projectivization.logHeight ((fieldSectionProjectivizationEquiv K ι).symm p)

theorem projectiveSectionLogHeight_ofVector (v : ι → K) (hv : v ≠ 0) :
    projectiveSectionLogHeight K ι (fieldSectionOfVector K ι v hv) = Height.logHeight v := by
  have h : (fieldSectionProjectivizationEquiv K ι) (Projectivization.mk K v hv) =
      fieldSectionOfVector K ι v hv := rfl
  rw [← h, projectiveSectionLogHeight, Equiv.symm_apply_apply, Projectivization.logHeight_mk]

/-- The projective section determined by an algebra point of a coordinate chart. -/
def fieldSectionOfChart (j : ι) (φ : Away 𝒢 (projCoord K j) →ₐ[K] K) :
    FieldSection (projToSpec K (ι → K)) :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ coordChart K ι j, by
    rw [Category.assoc, awayι_projCoord_projToSpec, Spec.algebraMap, ← Spec.map_comp]
    apply Spec.map_eq_id.mpr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact φ.commutes⟩

/-- The projective height of a chart point is the height of its tuple of affine ratios. -/
theorem projectiveSectionLogHeight_ofChart (j : ι) (φ : Away 𝒢 (projCoord K j) →ₐ[K] K) :
    projectiveSectionLogHeight K ι (fieldSectionOfChart K ι j φ) =
      Height.logHeight (fun i => φ (projRatio K ι j i)) := by
  obtain ⟨v, hvj, hOne, hv⟩ := exists_eq_projChartEval j φ
  subst φ
  have hv₀ : v ≠ 0 := fun h => hvj (congrFun h j)
  have h : fieldSectionOfChart K ι j (projChartEval v hvj) =
      fieldSectionOfVector K ι v hv₀ :=
    Subtype.ext (vectorProjMap_chart K ι v hv₀ hvj).symm
  rw [h, projectiveSectionLogHeight_ofVector]
  congr 1
  funext i
  rw [projRatio, projChartEval_awayMk, projEval_projCoord, hOne, one_pow, div_one]

theorem logHeight₁_projRatio_le_projectiveSectionLogHeight (j i : ι)
    (φ : Away 𝒢 (projCoord K j) →ₐ[K] K) :
    Height.logHeight₁ (φ (projRatio K ι j i)) ≤
      projectiveSectionLogHeight K ι (fieldSectionOfChart K ι j φ) := by
  rw [projectiveSectionLogHeight_ofChart]
  have hOne : φ (projRatio K ι j j) = 1 := by
    let ψ : Away 𝒢 (_root_.SymmetricAlgebra.ι K (ι → K) (Pi.single j 1)) →ₐ[K] K := φ
    exact (ψ.chartFunctional_apply (Pi.single j 1)).symm.trans ψ.chartFunctional_self
  simpa only [hOne, div_one] using
    (Height.logHeight₁_div_le_logHeight (fun q => φ (projRatio K ι j q)) i j)

/-- Northcott finiteness for rational sections of the projective scheme. -/
theorem northcott_projectiveSectionLogHeight [Northcott (Height.mulHeight₁ (K := K))] :
    Northcott (projectiveSectionLogHeight K ι) where
  finite_le b := (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := ι)) b).preimage
    (fieldSectionProjectivizationEquiv K ι).symm.injective.injOn

/-- The logarithmic height on a closed projective model is Northcott. -/
theorem exists_logHeight_northcott_of_projective_embedding
    [Northcott (Height.mulHeight₁ (K := K))]
    {X : Scheme.{u}} (f : X ⟶ B) (j : X ⟶ P) [IsClosedImmersion j]
    (hj : j ≫ projToSpec K (ι → K) = f) :
    ∃ h : FieldSection f → ℝ, Northcott h := by
  let jPoints : FieldSection f → FieldSection (projToSpec K (ι → K)) :=
    fun p => ⟨p.val ≫ j, by rw [Category.assoc, hj, p.property]⟩
  have hInj : Function.Injective jPoints := by
    intro p q h
    apply Subtype.ext
    apply (cancel_mono j).mp
    exact congrArg Subtype.val h
  refine ⟨projectiveSectionLogHeight K ι ∘ jPoints, ⟨fun b => ?_⟩⟩
  let := northcott_projectiveSectionLogHeight K ι
  exact (Northcott.finite_le (h := projectiveSectionLogHeight K ι) b).preimage hInj.injOn

end
end GonalityDensity

#print axioms GonalityDensity.fieldSectionProjectivizationEquiv
#print axioms GonalityDensity.projectiveSectionLogHeight_ofVector
#print axioms GonalityDensity.adjoin_range_projRatio_eq_top
#print axioms GonalityDensity.projectiveSectionLogHeight_ofChart
#print axioms GonalityDensity.logHeight₁_projRatio_le_projectiveSectionLogHeight
#print axioms GonalityDensity.northcott_projectiveSectionLogHeight
#print axioms GonalityDensity.exists_logHeight_northcott_of_projective_embedding
