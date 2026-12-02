import Theorem11PencilProjective
import DensityMordellLangGeneratingSectionRatios
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-! # The pencil of two generating sections over an affine base -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11
noncomputable section
universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤))

local notation "U[" i "]" => L.obj.nonvanishingLocus (s i)
local notation "D[" i "]" => Proj.basicOpen
  (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R i)

private noncomputable instance baseAlgebra (V : X.Opens) : Algebra R Γ(X, V) :=
  ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra

private def pencilChart {V : X.Opens} (i : Fin 2) (hV : V ≤ U[i]) :
    V.toScheme ⟶ projectiveLine R :=
  V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (GonalityDensity.sectionRatio L (s i) (s i.rev) hV)).toRingHom) ≫
    projectiveLine.polynomialChartι R i

set_option backward.isDefEq.respectTransparency false in
private theorem pencilChart_restrict {V W : X.Opens} (i : Fin 2) (hV : V ≤ U[i])
    (h : W ≤ V) :
    X.homOfLE h ≫ pencilChart (R := R) L s i hV =
      pencilChart (R := R) L s i (h.trans hV) := by
  unfold pencilChart
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc W V h, ← Spec.map_comp_assoc]
  congr 3
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C]
    exact ConcreteCategory.congr_hom
      ((X.baseRingToStructurePresheaf R).naturality (homOfLE h).op).symm r
  · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X] using
      GonalityDensity.sectionRatio_restrict L (s i) (s i.rev) hV h

private theorem pencilChart_overlap {V : X.Opens} (h₀ : V ≤ U[0]) (h₁ : V ≤ U[1]) :
    pencilChart (R := R) L s 0 h₀ = pencilChart (R := R) L s 1 h₁ := by
  unfold pencilChart
  congr 1
  apply GonalityDensity.polynomialChart_agree
  change GonalityDensity.sectionRatio L (s 0) (s 1) h₀ *
    GonalityDensity.sectionRatio L (s 1) (s 0) h₁ = 1
  rw [GonalityDensity.sectionRatio_mul, GonalityDensity.sectionRatio_self]

private theorem pencilChart_agree (i j : Fin 2) :
    pullback.fst (U[i]).ι (U[j]).ι ≫ pencilChart (R := R) L s i le_rfl =
      pullback.snd (U[i]).ι (U[j]).ι ≫ pencilChart (R := R) L s j le_rfl := by
  let e := (isPullback_opens_inf (U[i]) (U[j])).isoPullback
  apply (cancel_epi e.hom).mp
  simp only [e, IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc, pencilChart_restrict]
  fin_cases i <;> fin_cases j
  · rfl
  · exact pencilChart_overlap L s inf_le_left inf_le_right
  · exact (pencilChart_overlap L s inf_le_right inf_le_left).symm
  · rfl

/-- Two sections generating a line bundle define a morphism to the projective line. -/
def liftedPencil (hCover : ⨆ i, U[i] = ⊤) : X ⟶ projectiveLine R :=
  (X.openCoverOfIsOpenCover (fun i ↦ U[i]) (.mk hCover)).glueMorphisms
    (fun i ↦ pencilChart (R := R) L s i le_rfl) (pencilChart_agree L s)

private theorem ι_liftedPencil (hCover : ⨆ i, U[i] = ⊤) (i : Fin 2) :
    (U[i]).ι ≫ liftedPencil (R := R) L s hCover = pencilChart (R := R) L s i le_rfl :=
  Scheme.Cover.ι_glueMorphisms _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pencilChart_toBase (i : Fin 2) :
    pencilChart (R := R) L s i le_rfl ≫ (projectiveLine R ↘ Spec (.of R)) =
      (U[i]).ι ≫ (X ↘ Spec (.of R)) := by
  rw [pencilChart, Category.assoc, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp]
  have h : (CommRingCat.ofHom (algebraMap R (Polynomial R))) ≫
      CommRingCat.ofHom (Polynomial.aeval (R := R)
        (GonalityDensity.sectionRatio L (s i) (s i.rev) le_rfl)).toRingHom =
      (X.baseRingToStructurePresheaf R).app (op (U[i])) := by
    apply CommRingCat.hom_ext
    ext r
    exact Polynomial.aeval_C _ _
  rw [h, Scheme.baseRingToStructurePresheaf_app_eq_appLE, Spec.map_comp,
    ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc,
    Scheme.Opens.toSpecΓ_top, Category.assoc, ← Scheme.isoSpec_Spec_inv,
    Scheme.toSpecΓ_isoSpec_inv, Category.comp_id, Scheme.Hom.resLE_comp_ι]

set_option backward.isDefEq.respectTransparency false in
theorem liftedPencil_over (hCover : ⨆ i, U[i] = ⊤) : (liftedPencil (R := R) L s hCover).IsOver (Spec (.of R)) := by
  constructor
  apply (X.openCoverOfIsOpenCover (fun i ↦ U[i]) (.mk hCover)).hom_ext
  intro i
  change (U[i]).ι ≫ liftedPencil (R := R) L s hCover ≫ (projectiveLine R ↘ Spec (.of R)) =
    (U[i]).ι ≫ (X ↘ Spec (.of R))
  rw [← Category.assoc, ι_liftedPencil]
  exact pencilChart_toBase L s i

set_option backward.isDefEq.respectTransparency false in
theorem liftedPencil_preimage (hCover : ⨆ i, U[i] = ⊤) (j : Fin 2) :
    liftedPencil (R := R) L s hCover ⁻¹ᵁ D[j] = U[j] := by
  ext x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
  let y : U[i] := ⟨x, hi⟩
  have he : liftedPencil (R := R) L s hCover x = pencilChart (R := R) L s i le_rfl y :=
    congrArg (fun g : (U[i]).toScheme ⟶ projectiveLine R ↦ g y) (ι_liftedPencil L s hCover i)
  change liftedPencil (R := R) L s hCover x ∈ D[j] ↔ x ∈ U[j]
  rw [he]
  by_cases h : j = i
  · subst j
    refine iff_of_true ?_ hi
    rw [← projectiveLine.opensRange_polynomialChartι]
    exact ⟨_, rfl⟩
  · have hj : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
    subst j
    have hc : pencilChart (R := R) L s i le_rfl ⁻¹ᵁ D[i.rev] =
        (U[i]).ι ⁻¹ᵁ U[i.rev] := by
      rw [pencilChart, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
        projectiveLine.polynomialChartι_preimage_basicOpen_rev, SpecMap_preimage_basicOpen]
      have hValue : (CommRingCat.ofHom (Polynomial.aeval (R := R)
          (GonalityDensity.sectionRatio L (s i) (s i.rev) le_rfl)).toRingHom).hom
            Polynomial.X = GonalityDensity.sectionRatio L (s i) (s i.rev) le_rfl :=
        Polynomial.aeval_X _
      rw [hValue, Scheme.Opens.toSpecΓ_preimage_basicOpen, GonalityDensity.basicOpen_sectionRatio]
      ext z
      exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨z.property, hz⟩⟩
    exact SetLike.ext_iff.mp hc y

/-- The pencil is finite if it is nonconstant on the integral closed fibre of
a proper scheme over a local ring. Nonconstancy is witnessed by a coordinate
nonvanishing at one point of that fibre and vanishing at another. -/
theorem exists_finite_pencil_of_lifted_sections [IsLocalRing R]
    [IsProper (X ↘ Spec (.of R))]
    [IrreducibleSpace (specialFiber R (X ↘ Spec (.of R))).left]
    [TopologicalSpace.NoetherianSpace (specialFiber R (X ↘ Spec (.of R))).left]
    (hdim : topologicalKrullDim (specialFiber R (X ↘ Spec (.of R))).left ≤ 1)
    (hcover : ∀ x : (specialFiber R (X ↘ Spec (.of R))).left,
      ∃ i : Fin 2, specialFiberι R (X ↘ Spec (.of R)) x ∈ U[i])
    (hnc : ∃ (i : Fin 2) (x y : (specialFiber R (X ↘ Spec (.of R))).left),
      specialFiberι R (X ↘ Spec (.of R)) x ∈ U[i] ∧
        specialFiberι R (X ↘ Spec (.of R)) y ∉ U[i]) :
    ∃ g : X ⟶ projectiveLine R, IsFinite g ∧ g.IsOver (Spec (.of R)) := by
  let f := X ↘ Spec (.of R)
  let C := (specialFiber R f).left
  let p : C ⟶ X := specialFiberι R f
  let q := projectiveLine R ↘ Spec (.of R)
  have hc : ⨆ i, U[i] = ⊤ := by
    apply GonalityDensity.opens_eq_top_of_covers_localClosedFibre f
    intro x hx
    have hr : x ∈ Set.range p := by
      change x ∈ Set.range (specialFiberι R f)
      rw [range_specialFiberι]
      exact hx
    obtain ⟨y, rfl⟩ := hr
    exact Opens.mem_iSup.mpr (hcover y)
  let g := liftedPencil (R := R) L s hc
  have hover : g.IsOver (Spec (.of R)) := liftedPencil_over L s hc
  have hgq : g ≫ q = f := hover.comp_over
  let : IsProper (g ≫ q) := hgq.symm ▸ (inferInstance : IsProper f)
  let : IsProper g := IsProper.of_comp g q
  have : IsClosedImmersion p := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_specialFiber R f).flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (IsLocalRing.residue R))
      IsLocalRing.residue_surjective)
  have hclosedmap := (p ≫ g).isClosedMap
  have hnc' : ∃ x y : C, (p ≫ g) x ≠ (p ≫ g) y := by
    obtain ⟨i, x, y, hx, hy⟩ := hnc
    refine ⟨x, y, fun h ↦ hy ?_⟩
    change p y ∈ U[i]
    rw [← liftedPencil_preimage (R := R) L s hc i]
    change (p ≫ g) y ∈ D[i]
    rw [← h]
    change p x ∈ g ⁻¹ᵁ D[i]
    rwa [liftedPencil_preimage (R := R) L s hc i]
  have hη : ¬ IsClosed ({(p ≫ g) (genericPoint C)} : Set (projectiveLine R)) := by
    intro h
    obtain ⟨x, y, hxy⟩ := hnc'
    have hpt (z : C) : (p ≫ g) z = (p ≫ g) (genericPoint C) := by
      exact ((genericPoint_specializes z).map (p ≫ g).continuous).mem_closed h rfl
    exact hxy ((hpt x).trans (hpt y).symm)
  refine ⟨g, ?_, hover⟩
  apply GonalityDensity.isFinite_of_quasiFiniteAt_localClosedFibre g q
  intro x hx
  let T : Set C := (p ≫ g) ⁻¹' {g x}
  have hT : T.Finite := by
    by_cases hz : IsClosed ({g x} : Set (projectiveLine R))
    · apply Scheme.finite_of_isClosed_of_genericPoint_notMem hdim
        (hz.preimage (p ≫ g).continuous)
      intro h
      exact hη (by rwa [show (p ≫ g) (genericPoint C) = g x from h])
    · apply (Set.finite_singleton (genericPoint C)).subset
      intro y hy
      by_contra hne
      have hyc := Scheme.isClosed_singleton_of_ne_genericPoint hdim hne
      have him := hclosedmap _ hyc
      rw [Set.image_singleton, show (p ≫ g) y = g x from hy] at him
      exact hz him
  have hfin : (g ⁻¹' {g x}).Finite := by
    apply (hT.image p).subset
    intro z hz
    have hz' : g z = g x := hz
    have hb : f z = IsLocalRing.closedPoint R := by
      rw [← hgq, Scheme.Hom.comp_apply, hz', hx]
    have hr : z ∈ Set.range p := by
      change z ∈ Set.range (specialFiberι R f)
      rw [range_specialFiberι]
      exact hb
    obtain ⟨y, rfl⟩ := hr
    exact ⟨y, hz, rfl⟩
  have : Finite (g.fiber (g x)) := (g.fiberHomeo (g x)).finite_iff.mpr hfin
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

#print axioms liftedPencil_over
#print axioms liftedPencil_preimage
#print axioms exists_finite_pencil_of_lifted_sections
end
end Theorem11
