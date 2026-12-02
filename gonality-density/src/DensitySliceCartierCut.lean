import DensityCommonSliceAvoidance
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open AlgebraicGeometry TopologicalSpace Topology
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u v

noncomputable section

open Scheme

/-- Evaluation of the dual functional of a global section on an open chart. -/
theorem local_evaluation_of_global_section {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (s : Γ(M, ⊤))
    (U : X.Opens) (t : Γ((ihom M).obj (𝟙_ X.Modules), U)) :
    ((M.dualHomUnitEquiv).symm (M.unitHomEquivTop.symm s)).app U t =
      (M.ihomObjEquiv (𝟙_ X.Modules) U t).val.app (op (Over.mk (𝟙 U)))
        (M.presheaf.map U.leTop.op s) := by
  let F : X.Modules ⥤ _root_.PresheafOfModules X.ringCatSheaf.obj :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let H := (ihom M).obj (𝟙_ X.Modules)
  let f := M.unitHomEquivTop.symm s
  let e := (ihom.ev M).app (𝟙_ X.Modules)
  let φ := (M.dualHomUnitEquiv).symm f
  have hφ : φ = (λ_ H).inv ≫ f ▷ H ≫ e := M.dualHomUnitEquiv_symm_apply f
  have hu := Functor.LaxMonoidal.left_unitality_inv F H
  have heps : Functor.LaxMonoidal.ε F = 𝟙 _ :=
    TauCeti.SheafOfModules.forget_ε X.sheaf
  rw [heps] at hu
  have hu' : (λ_ (F.obj H)).inv ≫ Functor.LaxMonoidal.μ F (𝟙_ _) H = F.map (λ_ H).inv := by
    convert hu using 1
    erw [id_whiskerRight, Category.id_comp]
  have hh : F.map φ = (λ_ (F.obj H)).inv ≫ F.map f ▷ F.obj H ≫
      Functor.LaxMonoidal.μ F M H ≫ F.map e := by
    calc
      F.map φ = F.map (λ_ H).inv ≫ F.map (f ▷ H ≫ e) :=
        (congrArg F.map hφ).trans (F.map_comp _ _)
      _ = F.map (λ_ H).inv ≫ F.map (f ▷ H) ≫ F.map e :=
        congrArg (fun k ↦ F.map (λ_ H).inv ≫ k) (F.map_comp _ _)
      _ = ((λ_ (F.obj H)).inv ≫ Functor.LaxMonoidal.μ F (𝟙_ _) H) ≫
          F.map (f ▷ H) ≫ F.map e :=
        congrArg (fun k ↦ k ≫ F.map (f ▷ H) ≫ F.map e) hu'.symm
      _ = (λ_ (F.obj H)).inv ≫ (Functor.LaxMonoidal.μ F (𝟙_ _) H ≫
          F.map (f ▷ H)) ≫ F.map e :=
        (Category.assoc _ _ _).trans
          (congrArg (fun k ↦ (λ_ (F.obj H)).inv ≫ k) (Category.assoc _ _ _).symm)
      _ = (λ_ (F.obj H)).inv ≫ (F.map f ▷ F.obj H ≫
          Functor.LaxMonoidal.μ F M H) ≫ F.map e :=
        congrArg (fun k ↦ (λ_ (F.obj H)).inv ≫ k ≫ F.map e)
          (Functor.LaxMonoidal.μ_natural_left F f H).symm
      _ = _ := congrArg (fun k ↦ (λ_ (F.obj H)).inv ≫ k) (Category.assoc _ _ _)
  have ht := congrArg (fun q ↦ q.app' (op U) t) hh
  change φ.app U t = e.val.app (op U)
    ((Functor.LaxMonoidal.μ F M H).app (op U)
      (TensorProduct.tmul Γ(X, U) (f.val.app (op U) (1 : Γ(X, U))) t)) at ht
  have hf : f.val.app (op U) (1 : Γ(X, U)) = M.presheaf.map U.leTop.op s := by
    rw [M.unitHomEquivTop_symm_val_app, one_smul]
  rw [hf] at ht
  exact ht.trans (_root_.SheafOfModules.ihom_ev_app_tmul M (𝟙_ X.Modules) U _ t)


/-- The effective Cartier divisor of a nonzero section avoids every point where the
section generates the line bundle. -/
theorem exists_effectiveCartier_avoiding_nonvanishingLocus {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ∧
      ∀ x ∈ L.obj.nonvanishingLocus s, x ∉ I.support := by
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := L.property
  have : L.obj.IsLocallyFree := inferInstanceAs M.IsLocallyFree
  have : L.obj.IsFiniteType := inferInstanceAs M.IsFiniteType
  let φ₀ := (L.obj.dualHomUnitEquiv).symm (L.obj.unitHomEquivTop.symm s)
  have hφ₀ : φ₀ ≠ 0 := by
    intro h
    apply hs
    have he := (L.obj.dualHomUnitEquiv).apply_symm_apply (L.obj.unitHomEquivTop.symm s)
    have he' := congrArg L.obj.unitHomEquivTop he
    simpa only [φ₀, L.obj.unitHomEquivTop.apply_symm_apply, h,
      Scheme.Modules.dualHomUnitEquiv_zero, Scheme.Modules.unitHomEquivTop_zero] using he'.symm
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let φ : (InvertibleSheaf.dual L).obj ⟶ 𝟙_ X.Modules := e.hom ≫ φ₀
  have hφ : φ ≠ 0 := fun h ↦ hφ₀ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp h)
  have := (InvertibleSheaf.dual L).mono_of_ne_zero_to_unit φ hφ
  refine ⟨φ.imageIdealSheaf, (InvertibleSheaf.dual L).isEffectiveCartier_imageIdealSheaf φ,
    ((InvertibleSheaf.dual L).mk_toInvertibleSheaf_imageIdealSheaf φ).trans
      (LineBundleClass.inv_mk L).symm, ?_⟩
  intro x hx
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization L.obj x
  let r := trivializationCoordinate L.obj t (𝟙 V)
    (L.obj.presheaf.map V.leTop.op s)
  have hxr : x ∈ X.basicOpen r := by
    change x ∈ X.basicOpen (trivializationCoordinate L.obj t (𝟙 V)
      (L.obj.presheaf.map V.leTop.op s))
    rw [← nonvanishingLocus_eq_basicOpen (M := L.obj) t (𝟙 V), nonvanishingLocus_map]
    exact ⟨hxV, hx⟩
  let ψ : L.obj.over V ⟶ (𝟙_ X.Modules : X.Modules).over V :=
    (trivializationCoordinateIso L.obj t).hom
  let D := (L.obj.ihomObjEquiv (𝟙_ X.Modules) V).symm ψ
  have heval : φ₀.app V D = r := by
    refine (local_evaluation_of_global_section L.obj s V D).trans ?_
    rw [show (L.obj.ihomObjEquiv (𝟙_ X.Modules) V) D = ψ from Equiv.apply_symm_apply _ _]
    rfl
  obtain ⟨d, hd⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app V)).2 D
  have hdr : φ.app V d = r := by
    change φ₀.app V (e.hom.app V d) = r
    rw [hd]
    exact heval
  have hr : r ∈ φ.imageIdealSheaf.sections V := hdr ▸ φ.app_mem_imageIdealSheaf_sections V d
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : X.affineOpens := ⟨W, hW⟩
  have hWV' : W ≤ V := hWV
  let rW := X.presheaf.map (homOfLE hWV').op r
  have hrW : rW ∈ φ.imageIdealSheaf.ideal U := by
    rw [← φ.imageIdealSheaf.sections_eq_ideal U]
    exact φ.imageIdealSheaf.map_mem_sections (homOfLE hWV') hr
  have hxrW : x ∈ X.basicOpen rW := by
    change x ∈ X.basicOpen (X.presheaf.map (homOfLE hWV').op r)
    rw [Scheme.basicOpen_res X r (homOfLE hWV').op]
    exact ⟨hxW, hxr⟩
  intro hxI
  have hz := (φ.imageIdealSheaf.mem_support_iff_of_mem (U := U) hxW).mp hxI
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp hz rW hrW hxrW

/-- An actual effective Cartier divisor of the specified line-bundle class
simultaneously lowers the dimension of every nonempty closed member of a finite
family. The divisor is chosen over the given infinite field. -/
theorem exists_effectiveCartier_simultaneous_dimension_drop
    {K : Type u} [Field K] [Infinite K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [NoetherianSpace X] (L : InvertibleSheaf X) (hL : L.IsGloballyGenerated)
    {idx : Type v} [Finite idx] (Z : idx → Set X) (hZ : ∀ i, IsClosed (Z i))
    (hdim : ∀ i, topologicalKrullDim (Z i) ≠ ⊤) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = LineBundleClass.mk L ∧
      ∀ i, Nonempty (Z i) →
        topologicalKrullDim ↥((Subtype.val : Z i → X) ⁻¹' (I.support : Set X)) <
          topologicalKrullDim (Z i) := by
  classical
  let T : Set X := ⋃ i, Subtype.val '' genericPoints (Z i)
  have hT : T.Finite := Set.finite_iUnion fun i ↦ by
    have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
    exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _
  let S := insert (genericPoint X) T
  let := (hT.insert (genericPoint X)).fintype
  obtain ⟨s, hs⟩ := exists_section_nonvanishing_at_finite_points (K := K) L hL
    (Subtype.val : S → X)
  have hs₀ : s ≠ 0 := by
    intro eq
    have hx := hs ⟨genericPoint X, Set.mem_insert _ _⟩
    simp only [eq, L.obj.nonvanishingLocus_zero] at hx
    exact hx
  obtain ⟨I, hI, hClass, hAvoid⟩ := exists_effectiveCartier_avoiding_nonvanishingLocus L s hs₀
  refine ⟨I, hI, by rw [hClass, inv_inv], fun i hi ↦ ?_⟩
  let := hi
  have : QuasiSober (Z i) := (hZ i).isClosedEmbedding_subtypeVal.quasiSober
  let U : Set (Z i) := (Subtype.val : Z i → X) ⁻¹' (I.support : Set X)ᶜ
  have hU : IsOpen U := I.support.isClosed.isOpen_compl.preimage continuous_subtypeVal
  have hDense : Dense U := (dense_iff_closure_eq.mpr genericPoints.closure).mono (fun x hx ↦
    hAvoid x (hs ⟨x.val, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩)⟩))
  have hc : Uᶜ = ((Subtype.val : Z i → X) ⁻¹' (I.support : Set X)) := by
    dsimp only [U]
    rw [Set.preimage_compl, compl_compl]
  rw [← hc]
  exact hU.topologicalKrullDim_compl_lt hDense (hdim i)

end

end GonalityDensity

#print axioms GonalityDensity.exists_effectiveCartier_avoiding_nonvanishingLocus

#print axioms GonalityDensity.exists_effectiveCartier_simultaneous_dimension_drop
