import DensityCubeAmpleProjectivity

/-! # Affine nonvanishing opens for powers of ample line bundles -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules GonalityDensity

namespace Paper63

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

private theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Algebra.FiniteType k Γ(X, U) := by
  let := f.sectionsAlgebra U
  rw [← RingHom.finiteType_algebraMap, f.algebraMap_sections]
  have hp := f.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU
    (show U ≤ f ⁻¹ᵁ ⊤ by simp)
  exact hp.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

section ScalarExtension

variable {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

private theorem eventually_exists_scalar_extension
    [CompactSpace X] [QuasiSeparatedSpace X] (s : Γ(M, ⊤))
    (r : Γ(X, M.nonvanishingLocus s)) :
    ∀ᶠ n in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow M n, ⊤),
      (TauCeti.tensorPow M n).presheaf.map (M.nonvanishingLocus s).leTop.op t =
        r • (TauCeti.tensorPow M n).presheaf.map (M.nonvanishingLocus s).leTop.op
          (tensorPowSection s n) := by
  have h := eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules)
    (U := (⊤ : X.Opens)) (by simpa using isCompact_univ)
    (by simpa using (isQuasiSeparated_univ : IsQuasiSeparated (Set.univ : Set X))) s r
  filter_upwards [h] with n hn
  obtain ⟨t, ht⟩ := hn
  let e := (λ_ (TauCeti.tensorPow M n)).hom
  refine ⟨e.app ⊤ t, ?_⟩
  refine (Scheme.Modules.Hom.naturality_apply e (M.nonvanishingLocus s).leTop t).symm.trans ?_
  have h₀ : (𝟙_ X.Modules ⊗ TauCeti.tensorPow M n).presheaf.map
      (M.nonvanishingLocus s).leTop.op t = _ := ht
  rw [h₀]
  exact (leftUnitor_hom_app_tmulRight r _).trans
    (congrArg (r • ·) (map_tensorPowSection (M.nonvanishingLocus s).leTop s n).symm)

end ScalarExtension

set_option maxHeartbeats 5000000 in
/-- An ample class on a finite-type scheme over a field provides a finite system of one
degree with affine charts and normalized coordinates generating each chart ring. -/
private theorem exists_projectiveSectionCoordinates_of_isAmple_pow
    [LocallyOfFiniteType f] [CompactSpace X] [QuasiSeparatedSpace X]
    (A : InvertibleSheaf X) (hA : (LineBundleClass.mk A).IsAmple) :
    ∃ (C : ProjectiveSectionCoordinates f) (n : ℕ), 0 < n ∧
      LineBundleClass.mk C.line = (LineBundleClass.mk A) ^ n := by
  classical
  obtain ⟨D, hDpos, hD⟩ := A.exists_common_power_nonvanishing_cover hA
  let M : X.Modules := TauCeti.tensorPow A.obj D
  let mInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    unfold M
    infer_instance
  let W (t : Γ(M, ⊤)) : X.Opens := @Scheme.Modules.nonvanishingLocus X M mInv ⊤ t
  have hM (x : X) : ∃ t : Γ(M, ⊤), x ∈ W t ∧ IsAffineOpen (W t) := hD x
  choose s hx ha using hM
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (W (s x) : Set X))
    (fun x ↦ (W (s x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let U (i : I) := W (s i)
  have hcover : ⨆ i : I, U i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩
  have hGen (i : I) : letI := f.sectionsAlgebra (U i)
      ∃ T : Finset Γ(X, U i), Algebra.adjoin k (T : Set Γ(X, U i)) = ⊤ :=
    (finiteType_sectionsAlgebra f (ha i)).out
  choose T hT using hGen
  let Z := Σ i : I, ↥(T i)
  have hAll : ∀ᶠ n in Filter.atTop, ∀ z : Z, ∃ t : Γ(TauCeti.tensorPow M n, ⊤),
      (TauCeti.tensorPow M n).presheaf.map (U z.1).leTop.op t =
        z.2.1 • (TauCeti.tensorPow M n).presheaf.map (U z.1).leTop.op
          (tensorPowSection (s z.1) n) := by
    rw [Filter.eventually_all]
    exact fun z ↦ @eventually_exists_scalar_extension X M mInv _ _ (s z.1) z.2.1
  obtain ⟨n, hall⟩ := Filter.eventually_atTop.mp hAll
  let N := n + 1
  have hN : 0 < N := Nat.zero_lt_succ n
  choose r hr using hall N (Nat.le_succ n)
  let L : InvertibleSheaf X := ⟨TauCeti.tensorPow M N,
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorPow X M mInv N⟩
  let t (i : I) : Γ(L.obj, ⊤) := tensorPowSection (s i) N
  let v (z : Z) : Γ(L.obj, ⊤) := r z
  refine ⟨{
    line := L
    coords := I ⊕ Z
    finite := inferInstance
    sectionAt := Sum.elim t v
    chartIndex := I
    main := Sum.inl
    openAt := U
    covers := hcover
    affine := fun i ↦ ha i
    nonvanishing := ?_
    generates := ?_ }, D * N, Nat.mul_pos hDpos hN, ?_⟩
  · intro i
    exact (@Scheme.Modules.nonvanishingLocus_tensorPowSection X M mInv ⊤ (s i) N hN).symm
  · intro i
    exact ⟨T i, hT i, fun a ha ↦ ⟨Sum.inr ⟨i, ⟨a, ha⟩⟩, hr ⟨i, ⟨a, ha⟩⟩⟩⟩

  · change LineBundleClass.mk L = _
    have hL : LineBundleClass.mk L = LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow A D) N) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (by
        change TauCeti.tensorPow (TauCeti.tensorPow A.obj D) N = _
        rw [InvertibleSheaf.tensorPow_obj, InvertibleSheaf.tensorPow_obj])⟩
    rw [hL, LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, pow_mul]

private theorem projectiveCoordinate_preimage {f : X ⟶ Spec (.of k)}
    (C : ProjectiveSectionCoordinates f) (j : C.coords) :
    C.toPolynomialProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule C.coords k)
      (MvPolynomial.X j) = C.line.obj.nonvanishingLocus (C.sectionAt j) := by
  ext x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (C.covers.symm ▸ Opens.mem_top x)
  let U := C.openAt i
  let z : U.toScheme := ⟨x, hi⟩
  let H := MvPolynomial.homogeneousSubmodule C.coords k
  let B := Proj.basicOpen H (MvPolynomial.X j)
  let W := C.line.obj.nonvanishingLocus (C.sectionAt j)
  change z ∈ U.ι ⁻¹ᵁ (C.toPolynomialProj ⁻¹ᵁ B) ↔ z ∈ U.ι ⁻¹ᵁ W
  rw [← Scheme.Hom.comp_preimage, C.chart_comp_toPolynomialProj]
  suffices C.chartHom i ⁻¹ᵁ B = U.ι ⁻¹ᵁ W by rw [this]
  rw [ProjectiveSectionCoordinates.chartHom,
    Proj.fromOfGlobalSections_preimage_basicOpen H _ _ one_pos
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k j)),
    ProjectiveSectionCoordinates.chartEval_X]
  apply U.ι.image_injective
  change U.ι ''ᵁ U.toScheme.basicOpen (U.topIso.inv (C.chartRatio i j)) = U.ι ''ᵁ (U.ι ⁻¹ᵁ W)
  rw [Scheme.Opens.ι_image_basicOpen_topIso_inv,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have h := congrArg (C.line.obj.nonvanishingLocus (U := U)) (C.chartRatio_smul i j)
  rw [nonvanishingLocus_smul, nonvanishingLocus_map, nonvanishingLocus_map,
    ← C.nonvanishing i, inf_idem, inf_eq_left.mpr (X.basicOpen_le _)] at h
  exact h

private theorem isAffineOpen_nonvanishing_of_projectiveCoordinates {f : X ⟶ Spec (.of k)}
    [IsProper f] (C : ProjectiveSectionCoordinates f) (s : Γ(C.line.obj, ⊤)) :
    IsAffineOpen (C.line.obj.nonvanishingLocus s) := by
  let : Finite C.coords := C.finite
  let D : ProjectiveSectionCoordinates f :=
    { line := C.line
      coords := Option C.coords
      finite := inferInstance
      sectionAt := fun j ↦ j.elim s C.sectionAt
      chartIndex := C.chartIndex
      main := fun i ↦ some (C.main i)
      openAt := C.openAt
      covers := C.covers
      affine := C.affine
      nonvanishing := C.nonvanishing
      generates := fun i ↦ by
        obtain ⟨T, hT, hSections⟩ := C.generates i
        refine ⟨T, hT, fun r hr ↦ ?_⟩
        obtain ⟨j, hj⟩ := hSections r hr
        exact ⟨some j, hj⟩ }
  let : IsClosedImmersion D.toPolynomialProj := D.isClosedImmersion_toPolynomialProj
  have hAff : IsAffineOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule D.coords k)
      (MvPolynomial.X none)) :=
    Proj.isAffineOpen_basicOpen _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k none)) one_pos
  change IsAffineOpen (D.line.obj.nonvanishingLocus (D.sectionAt none))
  rw [← projectiveCoordinate_preimage D none]
  exact hAff.preimage D.toPolynomialProj

/-- Some positive tensor power of an ample line bundle on a proper scheme over a field
has a covering family of nonvanishing opens, and every section cuts an affine open. -/
theorem exists_tensorPower_affine_nonvanishing_cover [IsProper f]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ n : ℕ, 0 < n ∧
      (∀ x : X, ∃ s : Γ(TauCeti.tensorPow L.obj n, ⊤),
        x ∈ (TauCeti.tensorPow L.obj n).nonvanishingLocus s) ∧
      (∀ s : Γ(TauCeti.tensorPow L.obj n, ⊤),
        IsAffineOpen ((TauCeti.tensorPow L.obj n).nonvanishingLocus s)) := by
  have : CompactSpace X := hL.compactSpace
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨C, n, hn, hC⟩ := exists_projectiveSectionCoordinates_of_isAmple_pow f L hL
  let P := TauCeti.tensorPow L n
  have hP : LineBundleClass.mk P = (LineBundleClass.mk L) ^ n := LineBundleClass.mk_tensorPow L n
  obtain ⟨E₀⟩ := LineBundleClass.mk_eq_mk_iff.mp (hC.trans hP.symm)
  let E := E₀ ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj L n)
  refine ⟨n, hn, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (C.covers.symm ▸ Opens.mem_top x)
    refine ⟨E.hom.app ⊤ (C.sectionAt (C.main i)), ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_hom_app E, ← C.nonvanishing i]
    exact hi
  · intro s
    have h := isAffineOpen_nonvanishing_of_projectiveCoordinates C (E.symm.hom.app ⊤ s)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app E.symm] at h

#print axioms exists_tensorPower_affine_nonvanishing_cover

end
end Paper63
