import DensityMordellLangSpreadSmoothProper
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.GrpObj
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.NumberTheory.NumberField.Basic

/-! # Spreading an abelian variety over an open of the ring of integers -/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open NumberField nonZeroDivisors

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The spectrum of a fraction field has image the generic point of the domain. -/
theorem range_specAlgebraMap_fractionRing {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    Set.range (Spec.algebraMap R K) = {genericPoint (Spec (.of R))} := by
  apply Set.range_eq_singleton
  intro x
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change x.asIdeal.comap (algebraMap R K) = ⊥
  rw [x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)

set_option backward.isDefEq.respectTransparency false in
/-- Factoring a map whose image is the generic point through a nonempty open immersion
preserves that description of its image. -/
theorem range_eq_genericPoint_of_comp_openImmersion
    {T V S : Scheme.{u}} [IrreducibleSpace S] [IrreducibleSpace V]
    (a : T ⟶ V) (i : V ⟶ S) [IsOpenImmersion i]
    (h : Set.range (a ≫ i) = {genericPoint S}) :
    Set.range a = {genericPoint V} := by
  have hgen : genericPoint S ∈ Set.range (a ≫ i) := h.symm ▸ Set.mem_singleton _
  obtain ⟨x, hx⟩ := hgen
  have hx' : i (a x) = genericPoint S := hx
  have hp : IsGenericPoint (a x) Set.univ := by
    change closure {a x} = Set.univ
    rw [i.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      hx', genericPoint_closure, Set.preimage_univ]
  have hgenV : a x = genericPoint V := hp.eq (genericPoint_spec V)
  apply i.isOpenEmbedding.injective.image_injective
  rw [Set.image_singleton, ← hgenV, hx', ← h, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- An abelian variety spreads out as a smooth proper group scheme over an open
subscheme of the ring of integers. -/
theorem exists_smoothProper_group_model_over_open {k : Type u} [Field k] [NumberField k]
    (A : AbelianVariety k) :
    ∃ (V : Scheme.{u}) (j : V ⟶ Spec (.of (𝓞 k))) (b : Spec (.of k) ⟶ V),
      IsOpenImmersion j ∧ b ≫ j = Spec.algebraMap (𝓞 k) k ∧
        ∃ G : Grp (Over V), Smooth G.X.hom ∧ IsProper G.X.hom ∧
          Nonempty (Grp.mk A.toOver ≅ (Over.pullback b).mapGrp.obj G) := by
  classical
  let O := 𝓞 k
  let M := nonZeroDivisors O
  let D := M.localizationAwaySpecDiagram
  let c := M.localizationAwaySpecCone k
  let hc := M.localizationAwaySpecConeIsLimit k
  have haf {i j : (Finset M)ᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f) := by
    change IsAffineHom (M.localizationAwaySpecDiagram.map f)
    infer_instance
  have hcompact (i : (Finset M)ᵒᵖ) : CompactSpace (D.obj i) :=
    inferInstanceAs (CompactSpace (Spec (.of (M.localizationAwayDiagram.obj i.unop))))
  have hqs (i : (Finset M)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (M.localizationAwayDiagram.obj i.unop))))
  let A₀ : Over c.pt := A.toOver
  let : GrpObj A₀ := A.grpObj
  have hAf : LocallyOfFinitePresentation A₀.hom := inferInstanceAs (LocallyOfFinitePresentation A.toOver.hom)
  have hAq : QuasiCompact A₀.hom := inferInstanceAs (QuasiCompact A.toOver.hom)
  have hAqs : QuasiSeparated A₀.hom := inferInstanceAs (QuasiSeparated A.toOver.hom)
  obtain ⟨s, X, hG, e, hf, hq, hqsX, he⟩ := hc.exists_grpObj_pullback_iso A₀
  let a := c.π.app s
  let S := D.obj s
  let i := M.localizationAwaySpecToSpec s
  have hio : IsOpenImmersion i := inferInstance
  have hSnoeth : IsNoetherian S := isNoetherian_of_isOpenImmersion i
  have hSn : Nonempty S := ⟨a (IsLocalRing.closedPoint k)⟩
  have hSi : IrreducibleSpace S := i.isOpenEmbedding.irreducibleSpace
  let j₀ := Spec.algebraMap O k
  have hai : a ≫ i = j₀ := M.localizationAwaySpecCone_π_app_localizationAwaySpecToSpec k s
  have hRange : Set.range a = {genericPoint S} := range_eq_genericPoint_of_comp_openImmersion a i
    (by rw [hai]; exact range_specAlgebraMap_fractionRing)
  have hj₀Flat : Flat j₀ := by
    have : Module.Flat O k := IsLocalization.flat k M
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hj₀Pre : IsPreimmersion j₀ := IsPreimmersion.of_isLocalization M
  have hIm : Set.range j₀ ⊆ Set.range i := by
    rw [← hai]
    rintro z ⟨x, rfl⟩
    exact ⟨a x, rfl⟩
  have hSquare : IsPullback a (𝟙 _) i j₀ := by
    have hL := IsOpenImmersion.lift_uniq i j₀ hIm a hai
    rw [hL]
    exact IsOpenImmersion.isPullback_lift_id j₀ i hIm
  have haF : Flat a := MorphismProperty.of_isPullback (P := @Flat) hSquare.flip hj₀Flat
  have haM : Mono a := by
    constructor
    intro Z x y h
    apply (cancel_mono j₀).mp
    rw [← hai, ← Category.assoc, ← Category.assoc, h]
  have hSm := (structureMorphismProperty_iff_of_overIso @Smooth e).mpr A.smooth
  have hProp := (structureMorphismProperty_iff_of_overIso @IsProper e).mpr A.isProper
  obtain ⟨V, r, b, hr, hb, hSmooth, hProper⟩ :=
    exists_open_smooth_proper_of_generic a hRange X hSm hProp
  let G₀ := Grp.mk X
  let G := (Over.pullback r).mapGrp.obj G₀
  let e₀ : ((Over.pullback a).mapGrp.obj G₀).X ≅ A.toOver := e
  have he₀ : IsMonHom e₀.hom := he
  let eGrp : (Over.pullback a).mapGrp.obj G₀ ≅ Grp.mk A.toOver := Grp.mkIso' e₀
  let eComp := (Over.mapGrpPullbackCompOfEq b hb).app G₀
  exact ⟨V, r ≫ i, b, inferInstance, by rw [← Category.assoc, hb, hai],
    G, hSmooth, hProper, ⟨eGrp.symm ≪≫ eComp.symm⟩⟩

#print axioms exists_smoothProper_group_model_over_open

end
end GonalityDensity
