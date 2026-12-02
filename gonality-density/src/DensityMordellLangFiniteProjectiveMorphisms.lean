import DensityMordellLangFiniteMorphismsDenseOpen
import DensityMordellLangFiniteProjectiveCharts

/-!
# Projective height comparison for actual finite scheme morphisms

The target is shrunk to a principal affine open whose full preimage sits
in a standard affine chart of the source projective embedding.
-/

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
open TauCeti TauCeti.SymmetricAlgebra

namespace GonalityDensity

universe u

noncomputable section

variable {K : Type u} [Field K] [NumberField K]

local notation "Base" => Spec (CommRingCat.of K)

private abbrev projectiveScheme (K ι : Type u) [Field K] :=
  Proj (homogeneousSubmodule K (ι → K))

private abbrev standardChartRing (K ι : Type u) [Field K] [DecidableEq ι] (j : ι) :=
  Away (homogeneousSubmodule K (ι → K)) (projCoord K j)

omit [NumberField K] in
private theorem exists_mem_range_coordChart {ι : Type u} [Fintype ι] [DecidableEq ι]
    (z : projectiveScheme K ι) : ∃ j : ι, z ∈ Set.range (coordChart K ι j) := by
  have hCover : ⨆ j : ι, Proj.basicOpen (homogeneousSubmodule K (ι → K)) (projCoord K j) = ⊤ := by
    simpa only [projCoord_def, Pi.basisFun_apply] using
      iSup_basicOpen_ι_eq_top K (ι → K) (Pi.basisFun K ι)
        (Module.Basis.span_eq (Pi.basisFun K ι))
  obtain ⟨j, hj⟩ : ∃ j : ι, z ∈ Proj.basicOpen (homogeneousSubmodule K (ι → K))
      (projCoord K j) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [hCover]
    exact Set.mem_univ _
  refine ⟨j, ?_⟩
  change z ∈ (coordChart K ι j).opensRange
  rw [Proj.opensRange_awayι]
  exact hj

omit [NumberField K] in
private def algHomOfSpecMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ Spec.algebraMap K R = Spec.algebraMap K S) : R →ₐ[K] S :=
  { (Spec.preimage g).hom with
    commutes' := fun c => by
      have h : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage g =
          CommRingCat.ofHom (algebraMap K S) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        exact hg
      exact congrArg (fun e : CommRingCat.of K ⟶ CommRingCat.of S => e.hom c) h }

omit [NumberField K] in
@[simp]
private theorem specMap_algHomOfSpecMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ Spec.algebraMap K R = Spec.algebraMap K S) :
    Spec.map (CommRingCat.ofHom (algHomOfSpecMap g hg).toRingHom) = g :=
  Spec.map_preimage g

variable {X Y : Scheme.{u}} {ι μ : Type u} [Fintype ι] [DecidableEq ι]
  [Fintype μ] [DecidableEq μ]

/-- The height induced on rational sections by a morphism to projective space. -/
def projectiveHeightAlong {ν : Type u} [Fintype ν] [DecidableEq ν]
    {W : Scheme.{u}} {w₀ : W ⟶ Base} (e : W ⟶ projectiveScheme K ν)
    (he : e ≫ projToSpec K (ν → K) = w₀) (p : FieldSection w₀) : ℝ :=
  projectiveSectionLogHeight K ν ⟨p.val ≫ e, by rw [Category.assoc, he, p.property]⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem compare_over_projectiveCharts
    (f : X ⟶ Y) (y₀ : Y ⟶ Base)
    (eX : X ⟶ projectiveScheme K μ) (heX : eX ≫ projToSpec K (μ → K) = f ≫ y₀)
    (eY : Y ⟶ projectiveScheme K ι) (heY : eY ≫ projToSpec K (ι → K) = y₀)
    (i : μ) (j : ι) (I : Ideal (standardChartRing K ι j))
    (b : standardChartRing K ι j)
    (r : Spec (CommRingCat.of (standardChartRing K ι j ⧸ I)) ⟶ Y)
    (hr : r ≫ eY = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ coordChart K ι j)
    (w : Spec (CommRingCat.of (Localization.Away (Ideal.Quotient.mk I b))) ⟶ Y)
    (hw : w = Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ r)
    [IsOpenImmersion w] [IsFinite (pullback.snd f w)]
    (hSource : ∀ x : X, f x ∈ Set.range w → eX x ∈ Set.range (coordChart K μ i)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ p : FieldSection (f ≫ y₀),
      f (p.val (IsLocalRing.closedPoint K)) ∈ Set.range w →
      projectiveHeightAlong eX heX p ≤ C +
        D * projectiveHeightAlong eY heY ⟨p.val ≫ f, by rw [Category.assoc, p.property]⟩ := by
  let R := standardChartRing K ι j
  let C₀ := R ⧸ I
  let S := Localization.Away (Ideal.Quotient.mk I b)
  let q : R →ₐ[K] C₀ := Ideal.Quotient.mkₐ K I
  let ρ : R →ₐ[K] S := (IsScalarTower.toAlgHom K C₀ S).comp q
  have hwY : w ≫ eY =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ coordChart K ι j := by
    rw [hw, Category.assoc, hr, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hwOver : w ≫ y₀ = Spec.algebraMap K S := by
    rw [← heY, ← Category.assoc, hwY, Category.assoc, awayι_projCoord_projToSpec,
      Spec.algebraMap, ← Spec.map_comp, Spec.algebraMap]
    congr 1
  let Z := pullback f w
  let g := pullback.snd f w
  let a := pullback.fst f w
  have : IsAffine Z := isAffine_of_isAffineHom g
  let A := Γ(Z, ⊤)
  let η : Z ≅ Spec (CommRingCat.of A) := Z.isoSpec
  let z := η.inv ≫ g
  let m := Spec.preimage z
  let : Algebra S A := m.hom.toAlgebra
  let : Algebra K A := (m.hom.comp (algebraMap K S)).toAlgebra
  have hTower : IsScalarTower K S A := IsScalarTower.of_algebraMap_eq' rfl
  have hm : m.hom.Finite := by
    apply (IsFinite.SpecMap_iff m).mp
    rw [Spec.map_preimage]
    dsimp only [z]
    infer_instance
  have hFinite : Module.Finite S A := (RingHom.finite_algebraMap).mp hm
  have hZOver : z ≫ Spec.algebraMap K S = Spec.algebraMap K A := by
    rw [← Spec.map_preimage z, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    rfl
  have hSourceRange : Set.range (η.inv ≫ a ≫ eX) ⊆ Set.range (coordChart K μ i) := by
    rintro _ ⟨x, rfl⟩
    simp only [Scheme.Hom.comp_apply]
    apply hSource
    rw [← Scheme.Hom.comp_apply, pullback.condition]
    exact ⟨g (η.inv x), Scheme.Hom.comp_apply _ _ _ |>.symm⟩
  let σMap := IsOpenImmersion.lift (coordChart K μ i) (η.inv ≫ a ≫ eX) hSourceRange
  have hσFac : σMap ≫ coordChart K μ i = η.inv ≫ a ≫ eX := IsOpenImmersion.lift_fac _ _ _
  have hσOver : σMap ≫ Spec.algebraMap K (standardChartRing K μ i) =
      Spec.algebraMap K A := by
    rw [← awayι_projCoord_projToSpec, ← Category.assoc, hσFac]
    simp only [Category.assoc, heX]
    change η.inv ≫ pullback.fst f w ≫ f ≫ y₀ = _
    rw [pullback.condition_assoc, hwOver]
    simpa only [z, g, Category.assoc] using hZOver
  let σ := algHomOfSpecMap σMap hσOver
  let bInv : S := IsLocalization.Away.invSelf (Ideal.Quotient.mk I b)
  have hInv : ρ b * bInv = 1 := by
    change algebraMap C₀ S (Ideal.Quotient.mk I b) * bInv = 1
    exact IsLocalization.Away.mul_invSelf _
  have hLoc : IsLocalization.Away (q b) S := by
    change IsLocalization.Away (Ideal.Quotient.mk I b) S
    infer_instance
  have hGen := adjoin_localizedRatioGenerators_eq_top (B := S) q
    (Ideal.Quotient.mk_surjective (I := I)) b
  obtain ⟨C, D, hC, hD, hCompare⟩ :=
    exists_projectiveSectionLogHeight_le_of_finite_chart i j σ ρ b bInv hInv hGen
  refine ⟨C, D, hC, hD, fun p hp => ?_⟩
  have hpRange : Set.range (p.val ≫ f) ⊆ Set.range w := by
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    simpa only [Scheme.Hom.comp_apply, hx] using hp
  let t := IsOpenImmersion.lift w (p.val ≫ f) hpRange
  have ht : t ≫ w = p.val ≫ f := IsOpenImmersion.lift_fac _ _ _
  let u := pullback.lift p.val t ht.symm
  let u' := u ≫ η.hom
  have hPointOver : u' ≫ Spec.algebraMap K A = Spec.algebraMap K K := by
    rw [← hZOver]
    simp only [u', z, Category.assoc, Iso.hom_inv_id_assoc, ← hwOver]
    change pullback.lift p.val t ht.symm ≫ pullback.snd f w ≫ w ≫ y₀ = _
    rw [pullback.lift_snd_assoc, ← Category.assoc, ht, Category.assoc, p.property,
      Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let x := algHomOfSpecMap u' hPointOver
  have hXPoint : (fieldSectionOfChart K μ i (x.comp σ)).val = p.val ≫ eX := by
    change Spec.map (CommRingCat.ofHom (x.comp σ).toRingHom) ≫ coordChart K μ i = _
    rw [show CommRingCat.ofHom (x.comp σ).toRingHom =
      CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom x.toRingHom from rfl,
      Spec.map_comp, Category.assoc, specMap_algHomOfSpecMap, specMap_algHomOfSpecMap,
      hσFac]
    simp [u', u, a]
  have hYPoint : (fieldSectionOfChart K ι j
      ((x.comp (IsScalarTower.toAlgHom K S A)).comp ρ)).val = (p.val ≫ f) ≫ eY := by
    change Spec.map (CommRingCat.ofHom ((x.comp _).comp ρ).toRingHom) ≫ coordChart K ι j = _
    rw [show CommRingCat.ofHom ((x.comp (IsScalarTower.toAlgHom K S A)).comp ρ).toRingHom =
      CommRingCat.ofHom ρ.toRingHom ≫ (m ≫ CommRingCat.ofHom x.toRingHom) from rfl,
      Spec.map_comp, Spec.map_comp, Category.assoc, specMap_algHomOfSpecMap,
      Spec.map_preimage, Category.assoc, ← hwY]
    simp only [u', z, u, g, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd_assoc]
    rw [← Category.assoc, ht, Category.assoc]
  let pX : FieldSection (projToSpec K (μ → K)) :=
    ⟨p.val ≫ eX, by rw [Category.assoc, heX, p.property]⟩
  let pY : FieldSection (projToSpec K (ι → K)) :=
    ⟨(p.val ≫ f) ≫ eY, by rw [Category.assoc, heY, Category.assoc, p.property]⟩
  have hPX : fieldSectionOfChart K μ i (x.comp σ) = pX := Subtype.ext hXPoint
  have hPY : fieldSectionOfChart K ι j ((x.comp (IsScalarTower.toAlgHom K S A)).comp ρ) = pY :=
    Subtype.ext hYPoint
  change projectiveSectionLogHeight K μ pX ≤ C + D * projectiveSectionLogHeight K ι pY
  rw [← hPX, ← hPY]
  exact hCompare x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- A dominant morphism of integral schemes with projective coordinates that
is finite over a nonempty target open has a linear comparison of projective
heights on a dense target open where it is finite. -/
theorem exists_projectiveHeightAlong_le_of_finite_on_open
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (P : Y.Opens) (hP : (P : Set Y).Nonempty) [IsFinite (f ∣_ P)]
    (y₀ : Y ⟶ Base)
    (eX : X ⟶ projectiveScheme K μ) (heX : eX ≫ projToSpec K (μ → K) = f ≫ y₀)
    (eY : Y ⟶ projectiveScheme K ι) [IsClosedImmersion eY]
    (heY : eY ≫ projToSpec K (ι → K) = y₀) :
    ∃ (W : Y.Opens) (C D : ℝ), Dense (W : Set Y) ∧ W ≤ P ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ p : FieldSection (f ≫ y₀), f (p.val (IsLocalRing.closedPoint K)) ∈ W →
      projectiveHeightAlong eX heX p ≤ C +
        D * projectiveHeightAlong eY heY ⟨p.val ≫ f, by rw [Category.assoc, p.property]⟩ := by
  obtain ⟨i, hi⟩ := exists_mem_range_coordChart (eX (genericPoint X))
  let U := eX ⁻¹ᵁ (coordChart K μ i).opensRange
  have hU : (U : Set X).Nonempty := ⟨genericPoint X, hi⟩
  obtain ⟨V, hDenseV, hVP, hUV⟩ := exists_dense_open_le_preimage_subset_of_finite_on f P hP U hU
  have hV : genericPoint Y ∈ V := by
    obtain ⟨v, hv⟩ := hDenseV.nonempty
    exact (genericPoint_specializes v).mem_open V.isOpen hv
  obtain ⟨j, hj⟩ := exists_mem_range_coordChart (eY (genericPoint Y))
  let τ := coordChart K ι j
  let R := standardChartRing K ι j
  let Y₀ := pullback eY τ
  let r₀ := pullback.fst eY τ
  let e₀ := pullback.snd eY τ
  have hClosed : IsClosedImmersion e₀ := inferInstanceAs (IsClosedImmersion (pullback.snd eY τ))
  obtain ⟨I, η, hη⟩ := IsClosedImmersion.Spec_iff.mp hClosed
  let C₀ := R ⧸ I
  let r := η.inv ≫ r₀
  have hr : r ≫ eY = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ τ := by
    change (η.inv ≫ pullback.fst eY τ) ≫ eY = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (η.inv ≫ e₀) ≫ τ = _
    rw [hη, Iso.inv_hom_id_assoc]
  have hrImm : IsOpenImmersion r :=
    inferInstanceAs (IsOpenImmersion (η.inv ≫ pullback.fst eY τ))
  have hGeneric : genericPoint Y ∈ Set.range r := by
    have h₀ : genericPoint Y ∈ Set.range r₀ := by
      change genericPoint Y ∈ Set.range (pullback.fst eY τ)
      rw [Scheme.Pullback.range_fst]
      exact hj
    obtain ⟨t, ht⟩ := h₀
    refine ⟨η.hom t, ?_⟩
    change r₀ (η.inv (η.hom t)) = _
    have h : η.inv (η.hom t) = t := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    exact (congrArg r₀ h).trans ht
  obtain ⟨z, hz⟩ := hGeneric
  have hzV : z ∈ r ⁻¹ᵁ V := by
    change r z ∈ V
    rw [hz]
    exact hV
  obtain ⟨_, ⟨b₀, rfl⟩, hzb, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzV (r ⁻¹ᵁ V).isOpen
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b₀
  let S := Localization.Away (Ideal.Quotient.mk I b)
  let l : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of C₀) :=
    Spec.map (CommRingCat.ofHom (algebraMap C₀ S))
  let w := l ≫ r
  have hImmW : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (l ≫ r))
  have hl : Set.range l = (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I b) :
      Set (PrimeSpectrum C₀)) := by
    exact PrimeSpectrum.localization_away_comap_range S (Ideal.Quotient.mk I b)
  have hRangeW : Set.range w ⊆ V := by
    rintro _ ⟨p, rfl⟩
    change l p ∈ r ⁻¹ᵁ V
    have hp : l p ∈ Set.range l := Set.mem_range_self p
    rw [hl] at hp
    exact hsub hp
  have hSource (x : X) (hx : f x ∈ Set.range w) :
      eX x ∈ Set.range (coordChart K μ i) := hUV (hRangeW hx)
  have hFinW : IsFinite (pullback.snd f w) :=
    finite_pullback_snd_of_range_subset_finite_open f P w (hRangeW.trans hVP)
  obtain ⟨C, D, hC, hD, hCompare⟩ :=
    compare_over_projectiveCharts f y₀ eX heX eY heY i j I b r hr w rfl hSource
  refine ⟨w.opensRange, C, D, ?_, hRangeW.trans hVP, hC, hD, hCompare⟩
  have hzRange : z ∈ Set.range l := by
    rw [hl]
    exact hzb
  obtain ⟨p, hp⟩ := hzRange
  have hGen : genericPoint Y ∈ Set.range w := ⟨p, (congrArg r hp).trans hz⟩
  intro y
  apply closure_mono (Set.singleton_subset_iff.mpr hGen)
  rw [genericPoint_closure]
  exact Set.mem_univ _

/-- A finite dominant morphism of integral schemes with projective coordinates
has a linear comparison of projective heights on a dense target open. -/
theorem exists_projectiveHeightAlong_le_of_finite_dominant
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (y₀ : Y ⟶ Base)
    (eX : X ⟶ projectiveScheme K μ) (heX : eX ≫ projToSpec K (μ → K) = f ≫ y₀)
    (eY : Y ⟶ projectiveScheme K ι) [IsClosedImmersion eY]
    (heY : eY ≫ projToSpec K (ι → K) = y₀) :
    ∃ (W : Y.Opens) (C D : ℝ), Dense (W : Set Y) ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ p : FieldSection (f ≫ y₀), f (p.val (IsLocalRing.closedPoint K)) ∈ W →
      projectiveHeightAlong eX heX p ≤ C +
        D * projectiveHeightAlong eY heY ⟨p.val ≫ f, by rw [Category.assoc, p.property]⟩ := by
  obtain ⟨W, C, D, hW, _, hC, hD, hEstimate⟩ :=
    exists_projectiveHeightAlong_le_of_finite_on_open f ⊤ Set.univ_nonempty y₀ eX heX eY heY
  exact ⟨W, C, D, hW, hC, hD, hEstimate⟩

end
end GonalityDensity

#print axioms GonalityDensity.projectiveHeightAlong
#print axioms GonalityDensity.exists_projectiveHeightAlong_le_of_finite_on_open
#print axioms GonalityDensity.exists_projectiveHeightAlong_le_of_finite_dominant
