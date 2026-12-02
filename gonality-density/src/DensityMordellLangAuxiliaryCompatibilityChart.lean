import DensityMordellLangAuxiliaryFrameKernel
import DensityMordellLangProductHomogeneousMonomialSpan
import TauCeti.AlgebraicGeometry.LineBundle.Germ

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity
universe u v
noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- The actual compatibility equations are detected on any dense open
where the two lines have generating sections. Coordinates can be tested
after any injective map from the chart ring. -/
theorem externalAuxiliaryCompatibility_eq_zero_iff_crossProducts
    [IsIntegral Y] {I : Type v} {R : Type*} [CommRing R]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : I → Γ(E.obj, ⊤))
    {U : Y.Opens} (hU : genericPoint Y ∈ U) (ρ : Γ(Y, U) →+* R)
    (hρ : Function.Injective ρ)
    (bE : Γ(E.obj, U)) (bM : Γ(M.obj, U))
    (hE : U ≤ E.obj.nonvanishingLocus bE) (hM : U ≤ M.obj.nonvanishingLocus bM)
    (a c : I → Γ(Y, U))
    (ha : ∀ i, E.obj.presheaf.map U.leTop.op (q i) = a i • bE)
    (hc : ∀ i, M.obj.presheaf.map U.leTop.op (p i) = c i • bM) :
    externalAuxiliaryCompatibility (k := k) F M E e p q = 0 ↔
      ∀ i j, ρ (a i) * ρ (c j) = ρ (a j) * ρ (c i) := by
  let T := F.tensorProduct M
  let L := T.tensorProduct M
  let f : L.obj ≅ (F.obj ⊗ M.obj) ⊗ M.obj :=
    InvertibleSheaf.tensorProductObjIso T M ≪≫
      (tensorRight M.obj).mapIso (InvertibleSheaf.tensorProductObjIso F M)
  let b := e.inv.app U bE
  let v := (F.obj ⊗ M.obj).tmulRight bM b
  have hb : (F.obj ⊗ M.obj).nonvanishingLocus b = E.obj.nonvanishingLocus bE := by
    exact nonvanishingLocus_hom_app e.symm bE
  have hv : U ≤ ((F.obj ⊗ M.obj) ⊗ M.obj).nonvanishingLocus v := by
    change U ≤ ((F.obj ⊗ M.obj) ⊗ M.obj).nonvanishingLocus ((F.obj ⊗ M.obj).tmulRight bM b)
    rw [nonvanishingLocus_tmulRight, hb]
    exact le_inf hE hM
  have hres : Function.Injective (((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op) := by
    intro x y he
    let : Nonempty U := ⟨⟨genericPoint Y, hU⟩⟩
    have hh := L.map_injective_of_isIntegral U.leTop
    apply (ConcreteCategory.bijective_of_isIso (f.inv.app ⊤)).injective
    apply hh
    have hn (z : Γ((F.obj ⊗ M.obj) ⊗ M.obj, ⊤)) :
        L.obj.presheaf.map U.leTop.op (f.inv.app ⊤ z) =
          f.inv.app U (((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op z) :=
      (f.inv.mapPresheaf.naturality_apply U.leTop.op z).symm
    rw [hn, hn, he]
  have hlocal (i j : I) :
      ((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op
          ((F.obj ⊗ M.obj).tmulRight (p j) (e.inv.app ⊤ (q i))) =
        (a i * c j) • v := by
    have hn : (F.obj ⊗ M.obj).presheaf.map U.leTop.op (e.inv.app ⊤ (q i)) =
        e.inv.app U (E.obj.presheaf.map U.leTop.op (q i)) :=
      (e.inv.mapPresheaf.naturality_apply U.leTop.op (q i)).symm
    rw [map_tmulRight, hn, ha, hc, Hom.app_smul, tmulRight_smul, LinearMap.map_smul, smul_smul,
      mul_comm (c j)]
  constructor
  · intro h i j
    have hh : (F.obj ⊗ M.obj).tmulRight (p j) (e.inv.app ⊤ (q i)) =
        (F.obj ⊗ M.obj).tmulRight (p i) (e.inv.app ⊤ (q j)) :=
      sub_eq_zero.mp (congrFun h (i,j))
    rw [← map_mul, ← map_mul]
    apply congrArg ρ
    apply injective_smul_of_le_nonvanishingLocus hv
    exact (hlocal i j).symm.trans
      ((congrArg (((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op) hh).trans (hlocal j i))
  · intro h
    funext ij
    obtain ⟨i,j⟩ := ij
    apply sub_eq_zero.mpr
    apply hres
    change ((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op
          ((F.obj ⊗ M.obj).tmulRight (p j) (e.inv.app ⊤ (q i))) =
        ((F.obj ⊗ M.obj) ⊗ M.obj).presheaf.map U.leTop.op
          ((F.obj ⊗ M.obj).tmulRight (p i) (e.inv.app ⊤ (q j)))
    rw [hlocal, hlocal]
    have hh := h i j
    rw [← map_mul, ← map_mul] at hh
    exact congrArg (· • v) (hρ hh)


/-- The actual regular coordinate of a global section in a chosen chart basis. -/
def lineChartValue (L : InvertibleSheaf Y) {U : Y.Opens} (b : Γ(L.obj,U))
    (h : U ≤ L.obj.nonvanishingLocus b) (s : Γ(L.obj, ⊤)) : Γ(Y,U) :=
  Classical.choose ((surjective_smul_of_le_nonvanishingLocus h)
    (L.obj.presheaf.map U.leTop.op s))

theorem lineChartValue_smul (L : InvertibleSheaf Y) {U : Y.Opens} (b : Γ(L.obj,U))
    (h : U ≤ L.obj.nonvanishingLocus b) (s : Γ(L.obj, ⊤)) :
    lineChartValue L b h s • b = L.obj.presheaf.map U.leTop.op s :=
  Classical.choose_spec ((surjective_smul_of_le_nonvanishingLocus h)
    (L.obj.presheaf.map U.leTop.op s))


set_option backward.isDefEq.respectTransparency false in
/-- Chart values of a coefficient combination are the corresponding
combination of actual chart values. -/
theorem lineChartValue_baseSum {J : Type*} [Fintype J] (L : InvertibleSheaf Y)
    {U : Y.Opens} (b : Γ(L.obj,U)) (h : U ≤ L.obj.nonvanishingLocus b)
    (a : J → k) (s : J → Γ(L.obj, ⊤)) :
    lineChartValue L b h (∑ j, a j • s j) =
      ∑ j, ((Y.baseRingToStructurePresheaf k).app (op U)) (a j) * lineChartValue L b h (s j) := by
  apply injective_smul_of_le_nonvanishingLocus h
  change _ • b = _ • b
  rw [lineChartValue_smul, Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    presheaf_map_baseRingToStructurePresheaf_smul, mul_smul, lineChartValue_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The field-tensor test can use exactly the chart coordinates of the
actual numerator and frame sections. No point-density assumption enters. -/
theorem externalAuxiliaryCompatibility_eq_zero_iff_tensorValues
    [IsIntegral Y] {I : Type v} {R : Type*} [CommRing R]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : I → Γ(E.obj, ⊤))
    {U : Y.Opens} (hU : genericPoint Y ∈ U) (ρ : Γ(Y,U) →+* R)
    (hρ : Function.Injective ρ)
    (bE : Γ(E.obj,U)) (bM : Γ(M.obj,U))
    (hE : U ≤ E.obj.nonvanishingLocus bE) (hM : U ≤ M.obj.nonvanishingLocus bM) :
    externalAuxiliaryCompatibility (k := k) F M E e p q = 0 ↔
      ∀ i j, ρ (lineChartValue E bE hE (q i)) * ρ (lineChartValue M bM hM (p j)) =
        ρ (lineChartValue E bE hE (q j)) * ρ (lineChartValue M bM hM (p i)) :=
  externalAuxiliaryCompatibility_eq_zero_iff_crossProducts F M E e p q hU ρ hρ bE bM hE hM
    (fun i => lineChartValue E bE hE (q i)) (fun i => lineChartValue M bM hM (p i))
      (fun i => (lineChartValue_smul E bE hE (q i)).symm)
      (fun i => (lineChartValue_smul M bM hM (p i)).symm)

/-- Ratios of actual chart values are unchanged under a common factor
which is a unit on the test chart. -/
theorem externalAuxiliaryCompatibility_eq_zero_iff_scaledTensorValues
    [IsIntegral Y] {I : Type v} {R : Type*} [CommRing R]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : I → Γ(E.obj, ⊤))
    {U : Y.Opens} (hU : genericPoint Y ∈ U) (ρ : Γ(Y,U) →+* R)
    (hρ : Function.Injective ρ)
    (bE : Γ(E.obj,U)) (bM : Γ(M.obj,U))
    (hE : U ≤ E.obj.nonvanishingLocus bE) (hM : U ≤ M.obj.nonvanishingLocus bM)
    (c : I → R) (u : R) (hu : IsUnit u)
    (hc : ∀ i, c i = u * ρ (lineChartValue M bM hM (p i))) :
    externalAuxiliaryCompatibility (k := k) F M E e p q = 0 ↔
      ∀ i j, ρ (lineChartValue E bE hE (q i)) * c j =
        ρ (lineChartValue E bE hE (q j)) * c i := by
  rw [externalAuxiliaryCompatibility_eq_zero_iff_tensorValues F M E e p q hU ρ hρ bE bM hE hM]
  simp_rw [hc]
  exact (auxiliary_compatibility_common_unit_iff _ _ u hu).symm


set_option backward.isDefEq.respectTransparency false in
/-- The basis of the actual tensor of twists on the common pulled-back
projective chart is the product of the standard homogeneous bases. -/
theorem tensorHomogeneousChartGenerator_generates [Infinite k] {N : ℕ}
    (n : ℕ) (g : Fin n → (Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N+1) → k))))
    (d : Fin n → ℕ) {U : Y.Opens}
    (j : Fin n → Fin (N + 1)) (hj : ∀ i, U ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (j i)) :
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N (d i))
    let b := finTensorSection n D U (fun i => pulledBackFormChartGenerator (g i) (j i) (hj i) (d i))
    U ≤ (finTensorLine n D).obj.nonvanishingLocus b := by
  dsimp only
  intro y hy
  rw [mem_nonvanishingLocus_finTensorSection]
  refine ⟨hy, fun i => ?_⟩
  have he : (((InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N (d i))).obj).nonvanishingLocus
      (pulledBackFormChartGenerator (g i) (j i) (hj i) (d i)) = U := by
    change ((Scheme.Modules.pullback (g i)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N+1) → k)) (d i : ℤ))).nonvanishingLocus
        ((g i).pullbackSectionsLE _ _ U (hj i) (Proj.twistingSheaf.chartGenerator (d i : ℤ)
          (_root_.SymmetricAlgebra.ι k _ (Pi.basisFun k (Fin (N+1)) (j i))) _ _ le_rfl)) = U
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Proj.twistingSheaf.nonvanishingLocus_chartGenerator, inf_eq_left.mpr (hj i)]
  rwa [he]

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate of the actual ordered tensor of homogeneous forms is
the product of the explicit chart fractions in these bases. -/
theorem lineChartValue_finTensorHomogeneousForms [Infinite k] {N : ℕ}
    (n : ℕ) (g : Fin n → (Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N+1) → k))))
    (d : Fin n → ℕ)
    (F : ∀ i, TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N+1) → k) (d i))
    {U : Y.Opens} (j : Fin n → Fin (N + 1))
    (hj : ∀ i, U ≤ (g i) ⁻¹ᵁ standardFormChart (k := k) (j i)) :
    let D (i : Fin n) := (InvertibleSheaf.pullback (g i)).obj (projectiveTwistingLine k N (d i))
    let b := finTensorSection n D U (fun i => pulledBackFormChartGenerator (g i) (j i) (hj i) (d i))
    lineChartValue (finTensorLine n D) b (tensorHomogeneousChartGenerator_generates n g d j hj)
        (finTensorSection n D ⊤ (fun i => restrictedHomogeneousFormSection (g i) (F i))) =
      ∏ i, (g i).appLE _ _ (hj i) (homogeneousFormChartRatio (j i) (F i)) := by
  dsimp only
  apply injective_smul_of_le_nonvanishingLocus (tensorHomogeneousChartGenerator_generates n g d j hj)
  change _ • _ = _ • _
  rw [lineChartValue_smul]
  exact restrict_finTensorHomogeneousForms_eq_chartMonomial n g d F j hj

end
end GonalityDensity

#print axioms GonalityDensity.externalAuxiliaryCompatibility_eq_zero_iff_crossProducts
#print axioms GonalityDensity.externalAuxiliaryCompatibility_eq_zero_iff_tensorValues
#print axioms GonalityDensity.externalAuxiliaryCompatibility_eq_zero_iff_scaledTensorValues
#print axioms GonalityDensity.lineChartValue_baseSum
#print axioms GonalityDensity.lineChartValue_finTensorHomogeneousForms
