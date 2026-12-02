import DensityPicardNonspecialHilbertChart

/-!
# Canonical evaluation for relative effective Cartier divisors

The actual associated line bundle of an effective Cartier ideal carries a
section cutting out that ideal. For a relative effective Cartier divisor this
section is nonzero on every integral fibre. If the direct image of its
associated line bundle is invertible, the ideal is the canonical evaluation
ideal. This applies on arbitrary test schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {X S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The ideal of an effective Cartier divisor is cut out by a section of
the dual of the actual invertible ideal sheaf. -/
theorem exists_section_cutting_out_effectiveCartier {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    ∃ s : (InvertibleSheaf.trivial X).obj ⟶ hI.toInvertibleSheaf.dual.obj,
      lineBundleMapZeroIdeal (InvertibleSheaf.trivial X) hI.toInvertibleSheaf.dual s = I := by
  let P := InvertibleSheaf.trivial X
  let K := hI.toInvertibleSheaf
  let L := K.dual
  have hclass : LineBundleClass.mk (P.tensorProduct L.dual) = LineBundleClass.mk K := by
    dsimp only [P, L]
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial,
      ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv, one_mul]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  let e' : (P.tensorProduct L.dual).obj ≅ I.sheaf :=
    e ≪≫ eqToIso hI.toInvertibleSheaf_obj
  let φ := e'.hom ≫ I.sheafι
  let E := InvertibleSheaf.tensorRightDualEquivalence L
  let ψ : E.functor.obj P.obj ⟶ E.functor.obj L.obj :=
    (P.tensorProductObjIso L.dual).inv ≫ φ ≫ L.evaluationDualIso.inv
  obtain ⟨s, hs⟩ := E.functor.map_surjective ψ
  have hs' : s ▷ L.dual.obj = ψ := hs
  have hφ : InvertibleSheaf.twistedToUnit P L s = φ := by
    rw [InvertibleSheaf.twistedToUnit_def, hs']
    simp [ψ]
  refine ⟨s, ?_⟩
  change (InvertibleSheaf.twistedToUnit P L s).imageIdealSheaf = I
  rw [hφ, Hom.imageIdealSheaf_comp_iso]
  ext U z
  rw [Hom.imageIdealSheaf_ideal, Hom.mem_imageIdeal]
  exact ⟨fun ⟨v, hv⟩ ↦ (I.sections_eq_ideal U) ▸ (hv ▸ I.sheafι_app_mem U v), fun hz ↦
    ⟨I.sectionMk z ((I.sections_eq_ideal U).symm ▸ hz), by simp⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A relative effective Cartier ideal on a family with integral fibres is
its own canonical Abel evaluation ideal if its direct image is invertible. -/
theorem IsRelativeEffectiveCartier.eq_abelEvaluationZeroIdeal {f : X ⟶ S}
    {I : X.IdealSheafData} (hI : I.IsRelativeEffectiveCartier f)
    [∀ p : S, IsIntegral (f.fiber p)]
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
      ((pushforward f).obj hI.isEffectiveCartier.toInvertibleSheaf.dual.obj)) :
    I = abelEvaluationZeroIdeal f hI.isEffectiveCartier.toInvertibleSheaf.dual hN := by
  obtain ⟨s, hs⟩ := exists_section_cutting_out_effectiveCartier hI.isEffectiveCartier
  refine hs.symm.trans (lineBundleMapZeroIdeal_eq_abelEvaluationZeroIdeal f _ hN s ?_)
  intro p hp
  have hle : I ≤ (f.fiberι p).ker := hs ▸
    (lineBundleMapZeroIdeal_le_ker_iff (f.fiberι p)
      (InvertibleSheaf.trivial X) hI.isEffectiveCartier.toInvertibleSheaf.dual s).mpr hp
  have hc : I.comap (f.fiberι p) = ⊥ := le_bot_iff.mp (by
    apply le_map_iff_comap_le.mp
    rwa [map_bot])
  have hF : (I.comap (f.fiberι p)).IsEffectiveCartier :=
    (hI.comap_of_isPullback (IsPullback.of_hasPullback _ _)).isEffectiveCartier
  have hn := hF.genericPoint_notMem_support
  rw [hc, support_bot] at hn
  exact hn (by trivial)

/-- The Abel Hilbert condition on arbitrary tests follows from invertibility
of the actual direct image of the associated divisor line bundle. -/
theorem effectiveDivisor_eq_abelEvaluationZeroIdeal {f : X ⟶ S}
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    {T : Over S} {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.left
      ((pushforward (pullback.fst T.hom f)).obj (effectiveDivisorAssociatedLineBundle f D).obj)) :
    D.val.val = abelEvaluationZeroIdeal (pullback.fst T.hom f)
      (effectiveDivisorAssociatedLineBundle f D) hN := by
  let hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
  have hgeom : GeometricallyIntegral (pullback.fst T.hom f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom f).flip inferInstance
  exact IsRelativeEffectiveCartier.eq_abelEvaluationZeroIdeal hD hN

#print axioms exists_section_cutting_out_effectiveCartier
#print axioms IsRelativeEffectiveCartier.eq_abelEvaluationZeroIdeal
#print axioms effectiveDivisor_eq_abelEvaluationZeroIdeal

end
end GonalityDensity
