import DensityAbelClosedImmersion
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Incidence
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
open MonoidalCategory MonoidalClosed
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

section FlatAffineBaseChange

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of A))]
  {q : Y ⟶ X}

private theorem unitHomEquivTop_pullback {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) :
    ((Scheme.Modules.pullback q).obj M).unitHomEquivTop
      ((pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map s) =
    q.pullbackSections M ⊤ (M.unitHomEquivTop s) := by
  change (((pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map s).app ⊤)
      (1 : Γ(Y, ⊤)) = q.pullbackSections M ⊤ (M.unitHomEquivTop s)
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback q).obj (𝟙_ X.Modules), ⊤) ↦
    ((Scheme.Modules.pullback q).map s).app ⊤ z) q.pullbackObjUnitIso_inv_app_one).trans
    (q.pullbackSections_naturality (𝟙_ X.Modules) ⊤ s (1 : Γ(X, ⊤)))

variable (H : IsPullback q (Y ↘ Spec (.of A)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K A))))
  [CompactSpace X] [QuasiSeparatedSpace X]

include H

/-- A nonzero section spanning `H⁰(X, M)` continues to generate the global sections after
arbitrary affine scalar extension from a field, including nonreduced coefficient rings. -/
theorem exists_smul_pullback_unitHom_of_finrank_le_one (M : X.Modules) [M.IsQuasicoherent]
    [FiniteDimensional K (Cohomology M 0)]
    (hM : Module.finrank K (Cohomology M 0) ≤ 1)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0)
    (t : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj M) :
    ∃ a : A, ((pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map s) ≫
      globalSectionsSmul _ (Scheme.Modules.baseRingToGlobalSections A Y a) = t := by
  let eX := cohomologyZeroBaseLinearEquiv K X M
  let eY := cohomologyZeroBaseLinearEquiv A Y ((Scheme.Modules.pullback q).obj M)
  let x := eX.symm (M.unitHomEquivTop s)
  let y := eY.symm (((Scheme.Modules.pullback q).obj M).unitHomEquivTop t)
  have hx : x ≠ 0 := by
    intro h
    apply hs
    apply M.unitHomEquivTop.injective
    rw [unitHomEquivTop_zero, ← eX.apply_symm_apply (M.unitHomEquivTop s)]
    exact (congrArg eX h).trans eX.map_zero
  have h₁ : Module.finrank K (Cohomology M 0) = 1 := le_antisymm hM
    (Nat.succ_le_iff.mpr (Module.finrank_pos_iff.mpr ⟨x, 0, hx⟩))
  obtain ⟨v, hv⟩ := (bijective_cohomologyBaseChange_zero H M).surjective y
  have htensor : ∃ a : A, a ⊗ₜ[K] x = v := by
    clear hv
    induction v using TensorProduct.inductionOn with
    | tmul a z =>
      obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one h₁ hx z
      exact ⟨b • a, smul_tmul _ _ _⟩
    | add v w hv hw =>
      obtain ⟨a, rfl⟩ := hv
      obtain ⟨b, rfl⟩ := hw
      exact ⟨a + b, add_tmul _ _ _⟩
  obtain ⟨a, rfl⟩ := htensor
  have he := congrArg eY hv
  rw [cohomologyBaseChange_tmul, eY.map_smul] at he
  rw [show eY y = ((Scheme.Modules.pullback q).obj M).unitHomEquivTop t from eY.apply_symm_apply _] at he
  change a • (cohomologyZeroBaseLinearEquiv A Y ((Scheme.Modules.pullback q).obj M))
      (q.cohomologyPullback M 0 x) = ((Scheme.Modules.pullback q).obj M).unitHomEquivTop t at he
  rw [cohomologyZeroBaseLinearEquiv_apply, q.cohomologyZeroEquiv_cohomologyPullback] at he
  have hx' : cohomologyZeroEquiv M x = M.unitHomEquivTop s := eX.apply_symm_apply _
  rw [hx'] at he
  let N := (Scheme.Modules.pullback q).obj M
  let r := Scheme.Modules.baseRingToGlobalSections A Y a
  let s' := (pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map s
  refine ⟨a, N.unitHomEquivTop.injective ?_⟩
  calc
    N.unitHomEquivTop (s' ≫ globalSectionsSmul N r) =
        (globalSectionsSmul N r).app ⊤ (N.unitHomEquivTop s') :=
      Scheme.Modules.unitHomEquivTop_comp N s' _
    _ = r • N.unitHomEquivTop s' := globalSectionsSmul_app_top_apply N _ _
    _ = N.unitHomEquivTop t := by rw [show N.unitHomEquivTop s' = _ from unitHomEquivTop_pullback s]; exact he

variable [Flat q]

/-- If the dual of an invertible sheaf has at most one global section up to scalar, every
functional after affine base change is a scalar multiple of the pullback of any chosen
nonzero functional. -/
theorem exists_smul_pullback_functional_of_finrank_le_one (L : InvertibleSheaf X)
    [FiniteDimensional K (Cohomology L.dual.obj 0)]
    (hL : Module.finrank K (Cohomology L.dual.obj 0) ≤ 1)
    (φ : L.obj ⟶ 𝟙_ X.Modules) (hφ : φ ≠ 0)
    (ψ : (Scheme.Modules.pullback q).obj L.obj ⟶ 𝟙_ Y.Modules) :
    ∃ a : A, ((Scheme.Modules.pullback q).map φ ≫ (pullbackObjUnitIso q).hom) ≫
      globalSectionsSmul _ (Scheme.Modules.baseRingToGlobalSections A Y a) = ψ := by
  let F := Scheme.Modules.pullback q
  let N := (ihom L.obj).obj (𝟙_ X.Modules)
  let N' := (ihom (F.obj L.obj)).obj (𝟙_ Y.Modules)
  have hNeq : L.dual.obj = N := InvertibleSheaf.dual_obj L
  have : N.IsQuasicoherent := hNeq ▸ (inferInstance : L.dual.obj.IsQuasicoherent)
  have : FiniteDimensional K (Cohomology N 0) := hNeq ▸ (inferInstance : FiniteDimensional K (Cohomology L.dual.obj 0))
  have hN : Module.finrank K (Cohomology N 0) ≤ 1 := hNeq ▸ hL
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let L' : SheafOfModules X.ringCatSheaf := L.obj
  have : L.obj.IsFinitePresentation := inferInstanceAs L'.IsFinitePresentation
  have := q.isIso_pullback_ihomComparison_app L.obj (𝟙_ X.Modules)
  let c : F.obj N ⟶ N' := (F.ihomComparison L.obj).app (𝟙_ X.Modules) ≫
    (ihom (F.obj L.obj)).map (pullbackObjUnitIso q).hom
  have : IsIso c := by dsimp only [c, F, N, N']; infer_instance
  have hcur : curry' φ ≠ 0 := by
    intro hz
    apply hφ
    rw [← uncurry'_curry' φ, hz]
    let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    simp only [uncurry', uncurry_eq, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, Limits.comp_zero]
  let t : 𝟙_ Y.Modules ⟶ F.obj N := curry' ψ ≫ inv c
  obtain ⟨a, ha⟩ := exists_smul_pullback_unitHom_of_finrank_le_one H N hN (curry' φ) hcur t
  refine ⟨a, ?_⟩
  let r : Γ(Y, ⊤) := Scheme.Modules.baseRingToGlobalSections A Y a
  let u : 𝟙_ Y.Modules ⟶ F.obj N := (pullbackObjUnitIso q).inv ≫ F.map (curry' φ)
  have ht : t ≫ c = curry' ψ := by simp [t]
  have hu : (u ≫ c) ≫ globalSectionsSmul N' r = curry' ψ := by
    rw [Category.assoc, ← globalSectionsSmul_naturality c, ← Category.assoc]
    exact (congrArg (· ≫ c) ha).trans ht
  have hU : uncurry' (u ≫ c) = F.map φ ≫ (pullbackObjUnitIso q).hom := by
    dsimp only [u, c, F]
    rw [← Category.assoc, uncurry'_natural_right]
    simp only [Category.assoc, ← q.pullback_map_uncurry', uncurry'_curry']
  rw [← hU, ← uncurry'_natural_right, ihom_map_globalSectionsSmul, hu, uncurry'_curry']

/-- On an affine scalar extension, a relative effective divisor whose class is identified with
the pullback of a divisor without a pencil is contained in that pullback at the level of ideal
sheaves. This comparison works over nonreduced affine base schemes. -/
theorem ideal_le_comap_of_pullback_class_eq [IsIntegral X]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier)
    [FiniteDimensional K (Cohomology hI.toInvertibleSheaf.dual.obj 0)]
    (h0 : Module.finrank K (Cohomology hI.toInvertibleSheaf.dual.obj 0) ≤ 1)
    (hclass : LineBundleClass.pullback q (LineBundleClass.mk hI.toInvertibleSheaf) =
      LineBundleClass.mk hJ.toInvertibleSheaf) :
    J ≤ I.comap q := by
  let L := hI.toInvertibleSheaf
  let eI : L.obj ≅ I.sheaf := eqToIso hI.toInvertibleSheaf_obj
  let mI : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let φ : L.obj ⟶ 𝟙_ X.Modules := eI.hom ≫ mI
  have hφ : φ ≠ 0 := by
    intro hz
    have hι : mI = 0 := (cancel_epi eI.hom).mp (by simpa only [CategoryTheory.Limits.comp_zero] using hz)
    obtain ⟨U, hxU, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI (genericPoint X)
    have : Nonempty U.val := ⟨⟨_, hxU⟩⟩
    have ha₀ : a ≠ 0 := fun h ↦ one_ne_zero (ha (show a • (1 : Γ(X, U)) = a • 0 by simp [h]))
    have haI : a ∈ I.sections U := by rw [I.sections_eq_ideal U, hUa]; exact Ideal.mem_span_singleton_self a
    have hab := congrArg (fun k : I.sheaf ⟶ 𝟙_ X.Modules ↦ k.app U (I.sectionMk a haI)) hι
    change I.sheafι.app U (I.sectionMk a haI) = 0 at hab
    exact ha₀ ((I.sheafι_app_sectionMk a haI).symm.trans hab)
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at hclass
  obtain ⟨e⟩ := hclass
  let F := Scheme.Modules.pullback q
  let eJ : F.obj L.obj ≅ J.sheaf :=
    eqToIso (InvertibleSheaf.pullback_obj_obj q L).symm ≪≫ e ≪≫ eqToIso hJ.toInvertibleSheaf_obj
  let mJ : J.sheaf ⟶ 𝟙_ Y.Modules := J.sheafι
  let mI' : (I.comap q).sheaf ⟶ 𝟙_ Y.Modules := (I.comap q).sheafι
  let ψ := eJ.hom ≫ mJ
  obtain ⟨a, ha⟩ := exists_smul_pullback_functional_of_finrank_le_one H L h0 φ hφ ψ
  let r : Γ(Y, ⊤) := Scheme.Modules.baseRingToGlobalSections A Y a
  let ψ' : J.sheaf ⟶ (I.comap q).sheaf := eJ.inv ≫ F.map eI.hom ≫ I.pullbackSheafHom q ≫
    globalSectionsSmul _ r
  have hψ' : ψ' ≫ mI' = mJ := by
    have hcomap : I.pullbackSheafHom q ≫ mI' =
        F.map mI ≫ (pullbackObjUnitIso q).hom := I.pullbackSheafHom_sheafι q
    apply (cancel_epi eJ.hom).mp
    dsimp only [ψ']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [globalSectionsSmul_naturality mI' r, reassoc_of% hcomap]
    exact (by simpa only [φ, mI, F, ψ, Functor.map_comp, Category.assoc, r] using ha)
  intro U x hx
  let z := J.sectionMk x ((J.sections_eq_ideal U).symm ▸ hx)
  have hmem := (I.comap q).sheafι_app_mem U.val (ψ'.app U.val z)
  have hx' : mI'.app U.val (ψ'.app U.val z) = x := by
    change (ψ' ≫ mI').app U.val z = x
    exact (congrArg (fun h : J.sheaf ⟶ 𝟙_ Y.Modules ↦ h.app U.val z) hψ').trans
      (J.sheafι_app_sectionMk _ _)
  exact (I.comap q).sections_eq_ideal U ▸ (hx' ▸ hmem)

variable [X.IsCurveOver K] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

/-- Over an arbitrary affine base change of a smooth curve, the pullback of a degree-`d`
effective divisor is the unique relative effective divisor of that degree with its line-bundle
class when `d` is below the gonality. The comparison includes nonreduced affine bases. -/
theorem eq_comap_of_affine_pullback_class_of_degree_lt_gonality
    (hK : IsIntegrallyClosedIn K X.functionField) {d : ℕ}
    (hd : d < gonality K X.functionField)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hdegI : (I.subschemeι ≫ X ↘ Spec (.of K)).finrank (IsLocalRing.closedPoint K) = d)
    {J : Y.IdealSheafData} (hJ : J.IsRelativeEffectiveCartier (Y ↘ Spec (.of A)))
    (hdegJ : ∀ a : Spec (.of A), (J.subschemeι ≫ Y ↘ Spec (.of A)).finrank a = d)
    (hclass : LineBundleClass.pullback q (LineBundleClass.mk hI.toInvertibleSheaf) =
      LineBundleClass.mk hJ.isEffectiveCartier.toInvertibleSheaf) : J = I.comap q := by
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K x
  have := InvertibleSheaf.finiteDimensional_cohomology_zero K
    (Scheme.IsCurveOver.coheight_le_one (k := K)) hI.toInvertibleSheaf.dual
  have hdegree : hI.toInvertibleSheaf.dual.eulerDegree K = d := by
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
      hI.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K I (IsLocalRing.closedPoint K), hdegI]
  have h0 := finrank_globalSections_le_one_of_degree_lt_gonality hK hI.toInvertibleSheaf.dual
    (by rw [hdegree]; exact_mod_cast hd)
  have hIrel := (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier I
    (X ↘ Spec (.of K))).mpr hI
  have hI' := hIrel.comap_of_isPullback H
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) K).le
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of K)) := hIrel.isFinite
  have : Flat (I.subschemeι ≫ X ↘ Spec (.of K)) := hIrel.flat
  have : IsProper (Y ↘ Spec (.of A)) := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of A)) :=
    RelativeDimensionLE.of_isPullback H
  have hrank : (J.subschemeι ≫ Y ↘ Spec (.of A)).finrank =
      ((I.comap q).subschemeι ≫ Y ↘ Spec (.of A)).finrank := by
    ext a
    rw [hdegJ a, I.finrank_comap_of_isPullback _ _ _ _ H,
      Subsingleton.elim ((Spec.map (CommRingCat.ofHom (algebraMap K A))) a)
        (IsLocalRing.closedPoint K), hdegI]
  exact (hJ.le_iff_eq_of_finrank_eq hI' hrank).mp
    (ideal_le_comap_of_pullback_class_eq H I hI hJ.isEffectiveCartier h0 hclass)

end FlatAffineBaseChange

#print axioms exists_smul_pullback_unitHom_of_finrank_le_one
#print axioms exists_smul_pullback_functional_of_finrank_le_one
#print axioms ideal_le_comap_of_pullback_class_eq
#print axioms eq_comap_of_affine_pullback_class_of_degree_lt_gonality

end

end GonalityDensity
