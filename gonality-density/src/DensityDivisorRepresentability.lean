import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Hilbert functors and properness of degree-divisor schemes
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry CartesianMonoidalCategory

namespace GonalityDensity

noncomputable section

universe u

private theorem isEffectiveCartier_of_finite_curve_subscheme {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
    [SmoothOfRelativeDimension 1 f] (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)] :
    I.IsEffectiveCartier := by
  let _ : X.Over (Spec (.of k)) := ⟨f⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth (X ↘ Spec (.of k)) := inferInstanceAs (Smooth f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hdim : topologicalKrullDim X = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension f
  have hgeneric : genericPoint X ∉ I.support := by
    intro hmem
    have hcl : closure {genericPoint X} ⊆ I.support :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) I.support.isClosed
    have hcl' : closure {genericPoint X} = Set.univ := genericPoint_spec X
    rw [hcl'] at hcl
    have hsurj : Function.Surjective I.subschemeι := by
      intro x
      apply Set.mem_range.mp
      rw [I.range_subschemeι]
      exact hcl (Set.mem_univ x)
    have hh : IsHomeomorph I.subschemeι :=
      isHomeomorph_iff_isEmbedding_surjective.mpr ⟨I.subschemeι.isEmbedding, hsurj⟩
    have hsmall := (I.subschemeι ≫ f).topologicalKrullDim_le
    rw [IsHomeomorph.topologicalKrullDim_eq _ hh, hdim, topologicalKrullDim_Spec,
      ringKrullDim_eq_zero_of_field] at hsmall
    exact (not_le_of_gt (by decide)) hsmall
  have htop : I.stalkIdeal (genericPoint X) = ⊤ :=
    not_ne_iff.mp ((not_congr (I.mem_support_iff_stalkIdeal_ne_top _)).mp hgeneric)
  refine (Scheme.IdealSheafData.isEffectiveCartier_iff_forall_exists_map_germ_eq_span_singleton I).mpr
    fun U x hx ↦ ?_
  rw [← I.stalkIdeal_eq_map U x hx]
  by_cases hη : x = genericPoint X
  · exact ⟨1, IsSMulRegular.one _, by subst hη; rw [htop, Ideal.span_singleton_one]⟩
  · let eta : CodimensionOnePoint X :=
      ⟨x, (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le).mpr hη⟩
    have : IsDiscreteValuationRing (X.presheaf.stalk x) := isDiscreteValuationRing_stalk_of_smooth k eta
    have : Nonempty U.val := ⟨⟨x, hx⟩⟩
    have hU : I.ideal U ≠ ⊥ := by
      intro hbot
      have hg : genericPoint X ∈ U.val := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U.val
      rw [I.stalkIdeal_eq_map U _ hg, hbot, Ideal.map_bot] at htop
      exact bot_ne_top htop
    have hbot : I.stalkIdeal x ≠ ⊥ := by
      have hi : Function.Injective (X.presheaf.germ U.val x hx).hom := germ_injective_of_isIntegral X x hx
      rw [I.stalkIdeal_eq_map U x hx]
      exact fun h ↦ hU ((Ideal.map_eq_bot_iff_of_injective hi).mp h)
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (I.stalkIdeal x)
    refine ⟨a, IsSMulRegular.of_ne_zero (fun h ↦ hbot ?_), ha⟩
    simp only [ha, h, Submodule.span_zero_singleton]

/-- A finite flat, finitely presented closed family on a smooth geometrically integral
relative curve is a relative effective Cartier divisor. The base may be nonreduced. -/
theorem isRelativeEffectiveCartier_of_finite_flat {X S : Scheme.{u}} (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (I : X.IdealSheafData)
    [IsFinite (I.subschemeι ≫ f)] [Flat (I.subschemeι ≫ f)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ f)] : I.IsRelativeEffectiveCartier f := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFinitePresentation I.subschemeι := locallyOfFinitePresentation_of_comp _ f
  apply (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_forall_isEffectiveCartier_comap_fiberι_of_smooth).mpr
  intro s
  have h : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have hfinite : IsFinite ((I.comap (f.fiberι s)).subschemeι ≫ f.fiberToSpecResidueField s) :=
    I.isFinite_comap_subschemeι_comp_of_isPullback h
  have hs : SmoothOfRelativeDimension 1 (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) h inferInstance
  exact @isEffectiveCartier_of_finite_curve_subscheme (S.residueField s) _ (f.fiber s)
    (f.fiberToSpecResidueField s) inferInstance hs (I.comap (f.fiberι s)) hfinite

/-- A finite flat, finitely presented closed family of degree `d` gives a degree-`d` relative
Cartier divisor. This is the comparison on points needed to reuse a Hilbert scheme. -/
def degreeDivisorEquivFiniteFlatSubscheme {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (d : ℕ) (T : Over S) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T) ≃
      {I : (pullback T.hom f).IdealSheafData //
        let p := I.subschemeι ≫ pullback.fst T.hom f
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ p.finrank = fun _ ↦ d} where
  toFun D := by
    have hD : D.val.val.IsRelativeEffectiveCartier (pullback.fst T.hom f) := D.val.property
    have : Smooth (pullback.fst T.hom f) := SmoothOfRelativeDimension.smooth 1 _
    exact ⟨D.val.val, hD.isFinite, hD.flat,
      TauCeti.locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier
        hD.isEffectiveCartier, D.property⟩
  invFun D := by
    obtain ⟨I, hfin, hfl, hfp, hr⟩ := D
    exact ⟨⟨I, isRelativeEffectiveCartier_of_finite_flat (pullback.fst T.hom f) I⟩, hr⟩
  left_inv D := Subtype.ext (Subtype.ext rfl)
  right_inv D := Subtype.ext rfl

/-- The degree-`d` Hilbert functor of finite locally free closed subschemes, expressed in the
same ideal-sheaf API as the Cartier divisor functor. -/
def finiteFlatHilbertSubfunctor {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) :
    Subfunctor (baseChangeIdealSheafFunctor f) where
  obj T := {I | let p := I.subschemeι ≫ pullback.fst T.unop.hom f
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ p.finrank = fun _ ↦ d}
  map {T T'} φ I hI := by
    obtain ⟨hfin, hfl, hfp, hr⟩ := hI
    let h := Over.isPullback_pullback_map_left f φ.unop
    refine ⟨I.isFinite_comap_subschemeι_comp_of_isPullback h,
      I.flat_comap_subschemeι_comp_of_isPullback h,
      I.locallyOfFinitePresentation_comap_subschemeι_comp_of_isPullback h,
      funext fun x ↦ ?_⟩
    exact (I.finrank_comap_of_isPullback _ _ _ _ h x).trans (congrFun hr (φ.unop.left x))

/-- On a smooth proper geometrically integral relative curve, the Hilbert functor of points
and the Cartier divisor functor agree, with their pullbacks on all test schemes. -/
def degreeDivisorIsoFiniteFlatHilbert {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ≅ (finiteFlatHilbertSubfunctor f d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (degreeDivisorEquivFiniteFlatSubscheme f d T.unop).toIso) (by
    intro T T' a
    apply ConcreteCategory.hom_ext
    intro D
    exact Subtype.ext rfl)

/-- A Hilbert scheme representing finite locally free degree-`d` closed subschemes provides
the precise degree-divisor representation required by the Abel morphism. -/
def degreeDivisorRepresentableByOfHilbert {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] {d : ℕ} {H : Over S}
    (r : (finiteFlatHilbertSubfunctor f d).toFunctor.RepresentableBy H) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H :=
  r.ofIso (degreeDivisorIsoFiniteFlatHilbert f d).symm

private theorem finiteType_of_finite_of_injective {A B C : CommRingCat.{u}} [IsNoetherianRing A]
    (v : A ⟶ B) (w : B ⟶ C) (hw : w.hom.Finite) (hi : Function.Injective w.hom)
    (h : (v ≫ w).hom.FiniteType) : v.hom.FiniteType := by
  let _ : Algebra A B := v.hom.toAlgebra
  let _ : Algebra B C := w.hom.toAlgebra
  let _ : Algebra A C := (v ≫ w).hom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  exact RingHom.finiteType_algebraMap.mpr
    ⟨fg_of_fg_of_fg A B C (RingHom.finiteType_algebraMap.mp h).out
      (Module.finite_def.mp (RingHom.finite_algebraMap.mp hw)) hi⟩

/-- Over a locally noetherian base, properness descends along a finite faithfully flat cover
of the source. Local finite type is the Artin–Tate lemma on affine charts. -/
theorem isProper_of_finite_flat_surjective_cover {X Y S : Scheme.{u}} [IsLocallyNoetherian S]
    (q : X ⟶ Y) (f : Y ⟶ S) [IsFinite q] [Flat q] [Surjective q] [IsProper (q ≫ f)] :
    IsProper f where
  toIsSeparated := IsSeparated.of_comp_surjective q f
  toUniversallyClosed := UniversallyClosed.of_comp_surjective q f
  toLocallyOfFiniteType := by
    constructor
    intro U hU V hV hVU
    have hW : IsAffineOpen (q ⁻¹ᵁ V) := hV.preimage q
    have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    apply finiteType_of_finite_of_injective _ (q.app V) (q.finite_app V hV) (q.app_injective V)
    have hc := (q ≫ f).finiteType_appLE hU hW
      (show q ⁻¹ᵁ V ≤ (q ≫ f) ⁻¹ᵁ U from (Opens.map q.base).monotone hVU)
    rw [q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact hc

/-- Any representatives of the degree-`d` divisor functors of a smooth proper relative curve
over a locally noetherian base are proper. Successive addition of a point is finite flat and
surjective. -/
theorem isProper_degreeDivisorRepresentative {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]
    (H : ℕ → Over S)
    (e : ∀ d, (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy (H d))
    (d : ℕ) : IsProper (H d).hom := by
  induction d with
  | zero =>
    have t : IsTerminal (H 0) := IsTerminal.ofUniqueHom (fun _ ↦ (e 0).homEquiv.symm default)
      fun _ m ↦ (e 0).homEquiv.injective (Subsingleton.elim _ _)
    let iso := t.uniqueUpToIso (Over.mkIdTerminal (X := S))
    have h : IsIso iso.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso iso).hom)
    have w : iso.hom.left = (H 0).hom := (Category.comp_id _).symm.trans (Over.w iso.hom)
    rw [← w]
    infer_instance
  | succ d hd =>
    let A := CartesianMonoidalCategory.fst (H d) (Over.mk f)
    let q := (e d).effectiveCartierAddition (e (d + 1))
    have hA : IsProper A.left := inferInstanceAs (IsProper (pullback.fst (H d).hom f))
    have h : IsProper (q.left ≫ (H (d + 1)).hom) := by
      rw [Over.w q, ← Over.w A]
      infer_instance
    exact isProper_of_finite_flat_surjective_cover q.left _

#print axioms isProper_of_finite_flat_surjective_cover
#print axioms isProper_degreeDivisorRepresentative
#print axioms isRelativeEffectiveCartier_of_finite_flat
#print axioms degreeDivisorEquivFiniteFlatSubscheme
#print axioms degreeDivisorIsoFiniteFlatHilbert
#print axioms degreeDivisorRepresentableByOfHilbert

end

end GonalityDensity
