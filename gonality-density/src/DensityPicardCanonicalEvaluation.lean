import DensityPicardEvaluationIdeal
import DensityPicardNonspecialSections
import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-!
# The canonical evaluation for the Abel construction

A surjective degree-zero cohomology comparison with a nonzero fibre of
sections forces the adjunction counit (the evaluation map) to stay nonzero
after that base change.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme
open scoped TensorProduct

namespace GonalityDensity

universe u

noncomputable section

private theorem evaluation_app_pullbackSections
    {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) (s : Γ((pushforward f).obj M, ⊤)) :
    ((pullbackPushforwardAdjunction f).counit.app M).app ⊤
      (f.pullbackSections ((pushforward f).obj M) ⊤ s) = s := by
  let adj := pullbackPushforwardAdjunction f
  have h := congr($(adj.right_triangle_components M).app (⊤ : S.Opens) s)
  rw [Scheme.Hom.pullbackSections_apply]
  exact h

/-- The canonical adjunction counit stays nonzero whenever the base-changed
space of sections is nonzero and all of it is obtained by scalar extension. -/
theorem pullback_counit_ne_zero_of_surjective_cohomology_zero
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (M : X.Modules) [Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj M) 0)]
    (h : Function.Surjective (cohomologyBaseChange H M 0)) :
    (Scheme.Modules.pullback g).map
      ((pullbackPushforwardAdjunction (X ↘ Spec (.of R))).counit.app M) ≠ 0 := by
  intro hz
  let f := X ↘ Spec (.of R)
  let N := (pushforward f).obj M
  let ev : (Scheme.Modules.pullback f).obj N ⟶ M := (pullbackPushforwardAdjunction f).counit.app M
  have hzero (x : Cohomology M 0) : g.cohomologyPullback M 0 x = 0 := by
    let s : Γ(N, ⊤) := cohomologyZeroEquiv M x
    have hnat := g.pullbackSections_naturality _ ⊤ ev (f.pullbackSections N ⊤ s)
    rw [evaluation_app_pullbackSections] at hnat
    have hz' : (Scheme.Modules.pullback g).map ev = 0 := hz
    rw [hz'] at hnat
    apply (cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M)).injective
    rw [g.cohomologyZeroEquiv_cohomologyPullback]
    have hs : g.pullbackSections M ⊤ s = 0 := hnat.symm.trans (by rfl)
    have h₀ : cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M) 0 = 0 := by
      rw [← cohomologyZeroBaseLinearEquiv_apply A Y]
      exact map_zero _
    exact hs.trans h₀.symm
  have hBC (t : A ⊗[R] Cohomology M 0) : cohomologyBaseChange H M 0 t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul a x => rw [cohomologyBaseChange_tmul, hzero, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨z, hz'⟩ := exists_ne (0 : Cohomology ((Scheme.Modules.pullback g).obj M) 0)
  obtain ⟨x, rfl⟩ := h z
  exact hz' (hBC x)

/-- Twisting a line-bundle map to the structure sheaf preserves nonvanishing after pullback. -/
theorem pullback_twistedToUnit_ne_zero {X Y : Scheme.{u}} (g : Y ⟶ X)
    (P L : InvertibleSheaf X) (φ : P.obj ⟶ L.obj)
    (hφ : (Scheme.Modules.pullback g).map φ ≠ 0) :
    (Scheme.Modules.pullback g).map (InvertibleSheaf.twistedToUnit P L φ) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom ≠ 0 := by
  let F := Scheme.Modules.pullback g
  let D := (InvertibleSheaf.pullback g).obj L.dual
  let E := (InvertibleSheaf.tensorRightDualEquivalence D).inverse
  let : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  have : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ by simp [E]⟩
  intro hz
  let i := F.map (InvertibleSheaf.tensorProductObjIso P L.dual).hom
  let e := F.map (InvertibleSheaf.evaluationDualIso L).hom ≫
    (Scheme.Modules.pullbackObjUnitIso g).hom
  have hi : Epi i := inferInstanceAs
    (Epi (F.map (InvertibleSheaf.tensorProductObjIso P L.dual).hom))
  have he : Mono e := inferInstanceAs
    (Mono (F.map (InvertibleSheaf.evaluationDualIso L).hom ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom))
  have h : i ≫ F.map (φ ▷ L.dual.obj) ≫ e = 0 := by
    change F.map (InvertibleSheaf.twistedToUnit P L φ) ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom = 0 at hz
    simpa only [i, e, InvertibleSheaf.twistedToUnit_def, F.map_comp, Category.assoc] using hz
  have hzero : F.map (φ ▷ L.dual.obj) = 0 :=
    (comp_eq_zero_iff_of_mono e).mp ((comp_eq_zero_iff_of_epi i).mp h)
  have hn := Functor.OplaxMonoidal.δ_natural_left F φ L.dual.obj
  rw [hzero, zero_comp] at hn
  apply hφ
  apply (Functor.map_eq_zero_iff E).mp
  change (F.map φ ▷ F.obj L.dual.obj) = 0
  calc
    _ = Functor.LaxMonoidal.μ F P.obj L.dual.obj ≫
        Functor.OplaxMonoidal.δ F P.obj L.dual.obj ≫ (F.map φ ▷ F.obj L.dual.obj) := by
      rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    _ = 0 := by rw [hn, comp_zero]

private theorem pullback_map_eq_zero_of_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (h : Y ⟶ X)
    {M N : X.Modules} (φ : M ⟶ N) (hz : (Scheme.Modules.pullback h).map φ = 0) :
    (Scheme.Modules.pullback (g ≫ h)).map φ = 0 := by
  have hn := (Scheme.Modules.pullbackComp g h).hom.naturality φ
  rw [Functor.comp_map, hz, Functor.map_zero, zero_comp] at hn
  exact (comp_eq_zero_iff_of_epi _).mp hn.symm

section Nonspecial

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
  [Flat (X ↘ Spec (.of R))]

local instance (p : PrimeSpectrum R) :
    (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
  ⟨pullback.snd (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩

variable {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) (L : InvertibleSheaf X)
  (h₁ : ∀ p : PrimeSpectrum R, Subsingleton (Cohomology
    ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 1))
  (h₀ : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField (Cohomology
    ((Scheme.Modules.pullback (projectiveResidueFiberMap (X := X) p)).obj L.obj) 0) = 1)

include hU hV hInter hUV h₁ h₀

/-- The actual evaluation map of a nonspecial line bundle is nonzero over every
scheme-theoretic residue fibre. -/
theorem nonspecial_counit_nonzero_on_residue_fibres (p : Spec (.of R)) :
    let f := X ↘ Spec (.of R)
    (Scheme.Modules.pullback (f.fiberι p)).map
      ((pullbackPushforwardAdjunction f).counit.app L.obj) ≠ 0 := by
  let q : PrimeSpectrum R := p
  let f := X ↘ Spec (.of R)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))
  let g := projectiveResidueFiberMap (X := X) q
  let E := (projectiveResidueFiber (X := X) q)
  have H : IsPullback g (E ↘ Spec (.of q.asIdeal.ResidueField)) f b :=
    IsPullback.of_hasPullback _ _
  have hnt : Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 0) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (h₀ q)
  have hb := bijective_lineBundle_cohomologyBaseChange_zero_of_residueFibers
    hU hV hInter hUV L h₁ H
  have hn : (Scheme.Modules.pullback g).map
      ((pullbackPushforwardAdjunction f).counit.app L.obj) ≠ 0 :=
    pullback_counit_ne_zero_of_surjective_cohomology_zero H L.obj hb.surjective
  let j := Spec.map (Scheme.Spec.residueFieldIso (.of R) p).hom
  have hj : j ≫ (Spec (.of R)).fromSpecResidueField p = b := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p,
      ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  let a : E ⟶ f.fiber p :=
    pullback.map f b f ((Spec (.of R)).fromSpecResidueField p) (𝟙 X) j
      (𝟙 (Spec (.of R))) (by simp) (by simpa using hj.symm)
  have ha : a ≫ f.fiberι p = g := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
    simp
  change (Scheme.Modules.pullback (f.fiberι p)).map
    ((pullbackPushforwardAdjunction f).counit.app L.obj) ≠ 0
  intro hz
  exact hn (ha ▸ pullback_map_eq_zero_of_comp a (f.fiberι p) _ hz)

/-- The canonical evaluation of a nonspecial line bundle on a projective relative curve
cuts out a finite flat relative Cartier divisor and recovers the original Picard class
up to tensoring by the actual invertible pushforward on the base. -/
theorem exists_finite_flat_nonspecial_evaluation_divisor
    [IsLocallyNoetherian X] [RelativeDimensionLE 1 (X ↘ Spec (.of R))]
    [∀ p : Spec (.of R), IsIntegral ((X ↘ Spec (.of R)).fiber p)] :
    let f := X ↘ Spec (.of R)
    ∃ (N : InvertibleSheaf (Spec (.of R))) (_ : N.obj = (pushforward f).obj L.obj)
      (I : X.IdealSheafData) (hI : I.IsRelativeEffectiveCartier f),
      IsFinite (I.subschemeι ≫ f) ∧ Flat (I.subschemeι ≫ f) ∧
      (∀ p : Spec (.of R), let _ := f.fiberOverSpecResidueField p
        ((I.subschemeι ≫ f).finrank p : ℤ) =
          LineBundleClass.eulerDegree ((Spec (.of R)).residueField p)
            (LineBundleClass.pullback (f.fiberι p) (LineBundleClass.mk L))) ∧
      LineBundleClass.mk hI.isEffectiveCartier.toInvertibleSheaf =
        LineBundleClass.pullback f (LineBundleClass.mk N) * (LineBundleClass.mk L)⁻¹ := by
  let f := X ↘ Spec (.of R)
  let N : InvertibleSheaf (Spec (.of R)) := ⟨(pushforward f).obj L.obj,
    isInvertible_lineBundle_pushforward_of_residueFibers hU hV hInter hUV L h₁ h₀⟩
  let P := (InvertibleSheaf.pullback f).obj N
  let φ : P.obj ⟶ L.obj := (pullbackPushforwardAdjunction f).counit.app L.obj
  let T := InvertibleSheaf.tensorProduct P L.dual
  let ψ : T.obj ⟶ 𝟙_ X.Modules := InvertibleSheaf.twistedToUnit P L φ
  have hψ (p : Spec (.of R)) : (Scheme.Modules.pullback (f.fiberι p)).map ψ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι p)).hom ≠ 0 :=
    pullback_twistedToUnit_ne_zero (f.fiberι p) P L φ
      (nonspecial_counit_nonzero_on_residue_fibres hU hV hInter hUV L h₁ h₀ p)
  have hI := isRelativeEffectiveCartier_imageIdealSheaf_of_fibrewise_nonzero f T ψ hψ
  refine ⟨N, rfl, ψ.imageIdealSheaf, hI, hI.isFinite, hI.flat, ?_, ?_⟩
  · intro p
    let _ := f.fiberOverSpecResidueField p
    have hbase : LineBundleClass.pullback (f.fiberι p) (LineBundleClass.mk P) = 1 := by
      change LineBundleClass.pullback (f.fiberι p)
        (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj N)) = 1
      rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, f.fiber_fac,
        ← LineBundleClass.pullback_comp]
      have hN : LineBundleClass.pullback ((Spec (.of R)).fromSpecResidueField p)
          (LineBundleClass.mk N) = 1 := Subsingleton.elim _ _
      rw [hN, LineBundleClass.pullback_one]
    have hT : LineBundleClass.pullback (f.fiberι p) (LineBundleClass.mk T) =
        (LineBundleClass.pullback (f.fiberι p) (LineBundleClass.mk L))⁻¹ := by
      change LineBundleClass.pullback (f.fiberι p)
        (LineBundleClass.mk (InvertibleSheaf.tensorProduct P L.dual)) = _
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_inv, hbase, one_mul]
    have hrank := finrank_evaluation_divisor_eq_eulerDegree f T ψ hψ p
    rw [hT, inv_inv] at hrank
    exact hrank.symm
  · rw [mk_evaluation_divisor_ideal_eq ψ hI.isEffectiveCartier,
      LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, LineBundleClass.inv_mk]

end Nonspecial

end

end GonalityDensity

#print axioms GonalityDensity.pullback_counit_ne_zero_of_surjective_cohomology_zero
#print axioms GonalityDensity.nonspecial_counit_nonzero_on_residue_fibres
#print axioms GonalityDensity.exists_finite_flat_nonspecial_evaluation_divisor
