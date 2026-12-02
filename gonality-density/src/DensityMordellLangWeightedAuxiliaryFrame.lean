import DensityMordellLangWeightedFactorExternal
import DensityMordellLangHypersurfaceSectionChains
import DensityMordellLangAuxiliarySectionGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped MonObj BigOperators

namespace GonalityDensity
universe u v
noncomputable section

/-- The actual ordered tensor line of a finite family. -/
def finTensorLine {Y : Scheme.{u}} : (n : ℕ) → (Fin n → InvertibleSheaf Y) → InvertibleSheaf Y
  | 0, _ => InvertibleSheaf.trivial Y
  | n + 1, D => (D 0).tensorProduct (finTensorLine n (fun i => D i.succ))

/-- The tensor section with components prescribed on the factors. -/
def finTensorSection {Y : Scheme.{u}} :
    (n : ℕ) → (D : Fin n → InvertibleSheaf Y) → (U : Y.Opens) →
      (∀ i, Γ((D i).obj, U)) → Γ((finTensorLine n D).obj, U)
  | 0, _, U, _ => (InvertibleSheaf.trivialObjIsoUnit Y).inv.app U (1 : Γ(Y, U))
  | n + 1, D, U, p =>
    let T := finTensorLine n (fun i => D i.succ)
    (InvertibleSheaf.tensorProductObjIso (D 0) T).inv.app U
      (tmulRight (D 0).obj (finTensorSection n (fun i => D i.succ) U (fun i => p i.succ)) (p 0))

theorem mk_finTensorLine {Y : Scheme.{u}} (n : ℕ) (D : Fin n → InvertibleSheaf Y) :
    LineBundleClass.mk (finTensorLine n D) = ∏ i, LineBundleClass.mk (D i) := by
  induction n with
  | zero => simp [finTensorLine]
  | succ n ih =>
    rw [finTensorLine, LineBundleClass.mk_tensorProduct, ih, Fin.prod_univ_succ]

set_option backward.isDefEq.respectTransparency false in
/-- The tensor section generates its line exactly where every factor
section generates its own line. -/
theorem mem_nonvanishingLocus_finTensorSection {Y : Scheme.{u}} (n : ℕ)
    (D : Fin n → InvertibleSheaf Y) (U : Y.Opens) (p : ∀ i, Γ((D i).obj, U)) (y : Y) :
    y ∈ (finTensorLine n D).obj.nonvanishingLocus (finTensorSection n D U p) ↔
      y ∈ U ∧ ∀ i, y ∈ (D i).obj.nonvanishingLocus (p i) := by
  induction n with
  | zero =>
    let M := InvertibleSheaf.trivial Y
    have := M.property
    let e := (InvertibleSheaf.trivialObjIsoUnit Y).symm
    let a₀ : Γ((𝟙_ Y.Modules), U) := (1 : Γ(Y, U))
    change y ∈ M.obj.nonvanishingLocus (e.hom.app U a₀) ↔ _
    rw [nonvanishingLocus_hom_app e]
    have h : nonvanishingLocus (𝟙_ Y.Modules) a₀ = U :=
      (nonvanishingLocus_unit (1 : Γ(Y, U))).trans Y.basicOpen_one
    rw [h]
    simp
  | succ n ih =>
    let T := finTensorLine n (fun i => D i.succ)
    let E := InvertibleSheaf.tensorProductObjIso (D 0) T
    have := (D 0).property
    have := T.property
    have := ((D 0).tensorProduct T).property
    change y ∈ ((D 0).tensorProduct T).obj.nonvanishingLocus
      (E.symm.hom.app U (tmulRight (D 0).obj
        (finTensorSection n (fun i => D i.succ) U (fun i => p i.succ)) (p 0))) ↔ _
    rw [nonvanishingLocus_hom_app E.symm, nonvanishingLocus_tmulRight,
      TopologicalSpace.Opens.mem_inf, ih, Fin.forall_fin_succ]
    tauto

set_option backward.isDefEq.respectTransparency false in
theorem finTensorSection_restrict {Y : Scheme.{u}} (n : ℕ) (D : Fin n → InvertibleSheaf Y)
    {U W : Y.Opens} (j : W ⟶ U) (p : ∀ i, Γ((D i).obj, U)) :
    (finTensorLine n D).obj.presheaf.map j.op (finTensorSection n D U p) =
      finTensorSection n D W (fun i => (D i).obj.presheaf.map j.op (p i)) := by
  induction n with
  | zero =>
    let e := (InvertibleSheaf.trivialObjIsoUnit Y).inv
    change (InvertibleSheaf.trivial Y).obj.presheaf.map j.op (e.app U (1 : Γ(Y, U))) =
      e.app W (1 : Γ(Y, W))
    have h := e.mapPresheaf.naturality_apply j.op (1 : Γ(Y, U))
    change e.app W (Y.presheaf.map j.op 1) =
      (InvertibleSheaf.trivial Y).obj.presheaf.map j.op (e.app U (1 : Γ(Y, U))) at h
    rw [map_one] at h
    exact h.symm
  | succ n ih =>
    let T := finTensorLine n (fun i => D i.succ)
    let e := (InvertibleSheaf.tensorProductObjIso (D 0) T).inv
    let z := tmulRight (D 0).obj
      (finTensorSection n (fun i => D i.succ) U (fun i => p i.succ)) (p 0)
    have h := e.mapPresheaf.naturality_apply j.op z
    change e.app W (((D 0).obj ⊗ T.obj).presheaf.map j.op z) =
      ((D 0).tensorProduct T).obj.presheaf.map j.op (e.app U z) at h
    refine h.symm.trans (congrArg (fun z => e.app W z) ?_)
    change ((D 0).obj ⊗ T.obj).presheaf.map j.op z =
      tmulRight (D 0).obj (finTensorSection n (fun i => D i.succ) W
        (fun i => (D i.succ).obj.presheaf.map j.op (p i.succ)))
          ((D 0).obj.presheaf.map j.op (p 0))
    dsimp only [z]
    rw [map_tmulRight, ih]



set_option backward.isDefEq.respectTransparency false in
/-- In a product trivialization, the tensor section of scalar multiples is
the product of those scalar coordinates times the tensor generator. -/
theorem finTensorSection_smul {Y : Scheme.{u}} (n : ℕ) (D : Fin n → InvertibleSheaf Y)
    (U : Y.Opens) (p : ∀ i, Γ((D i).obj, U)) (r : Fin n → Γ(Y, U)) :
    finTensorSection n D U (fun i => r i • p i) =
      (∏ i, r i) • finTensorSection n D U p := by
  induction n with
  | zero => simp [finTensorSection]
  | succ n ih =>
    let T := finTensorLine n (fun i => D i.succ)
    let e := (InvertibleSheaf.tensorProductObjIso (D 0) T).inv
    change e.app U (tmulRight (D 0).obj
      (finTensorSection n (fun i => D i.succ) U (fun i => r i.succ • p i.succ))
      (r 0 • p 0)) = (∏ i, r i) • _
    rw [ih, tmulRight_smul, LinearMap.map_smul, smul_smul, Fin.prod_univ_succ, mul_comm (∏ i : Fin n, r i.succ)]
    exact e.app_smul _ _

set_option backward.isDefEq.respectTransparency false in
/-- The transition function between two product frames is precisely the
product of the factor transition functions on the common chart. -/
theorem sectionRatio_finTensorSection {Y : Scheme.{u}} (n : ℕ) (D : Fin n → InvertibleSheaf Y)
    {U : Y.Opens} (p q : ∀ i, Γ((D i).obj, ⊤))
    (h : ∀ i, U ≤ (D i).obj.nonvanishingLocus (p i))
    (hT : U ≤ (finTensorLine n D).obj.nonvanishingLocus (finTensorSection n D ⊤ p)) :
    sectionRatio (finTensorLine n D) (finTensorSection n D ⊤ p) (finTensorSection n D ⊤ q) hT =
      ∏ i, sectionRatio (D i) (p i) (q i) (h i) := by
  symm
  apply eq_sectionRatio
  rw [finTensorSection_restrict, finTensorSection_restrict, ← finTensorSection_smul]
  congr 1
  funext i
  exact sectionRatio_smul (D i) (p i) (q i) (h i)

variable {k : Type u} [Field k] [Infinite k] {J : AbelianVariety k} {n N : ℕ}
local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "P" => Proj (homogeneousSubmodule k (Fin (N + 1) → k))
local notation "Z" => (∏ᶜ fun _ : Fin n => G)

/-- The external degree on factor i of the numerators in the auxiliary frame. -/
def weightedAuxiliaryMultidegree (w : Fin (n + 1) → ℕ) (s t : ℕ) (i : Fin (n + 1)) : ℕ :=
  (2 * s - t) * (w i ^ 2 * adjacentFactorMultiplicity i)

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic auxiliary and complementary classes multiply to the
external multidegree that supplies polynomial numerators. -/
theorem auxiliary_mul_sumFrame_class {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (s t : ℕ) (ht : t ≤ 2 * s)
    (c : LineBundleClass J.toScheme) (hSym : LineBundleClass.pullback (ι[G]).left c = c)
    (hCube : CubicalLineBundleClass J c) :
    (LineBundleClass.pullback (weightedAbelianDifference e w).left
      (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t) *
        LineBundleClass.pullback (weightedAbelianSum e w).left
          (differenceTargetClass (n := n) c) ^ s =
      ∏ i : Fin (n + 1), LineBundleClass.pullback (Pi.π X i).left
        ((LineBundleClass.pullback (e i).left c) ^ weightedAuxiliaryMultidegree w s t i) := by
  have hh := weightedSum_mul_weightedDifference_class e w c hSym hCube
  calc
    _ = (LineBundleClass.pullback (weightedAbelianSum e w).left (differenceTargetClass (n := n) c) *
        LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) c)) ^ s / weightedFactorClass e w c ^ t := by
        simp only [mul_pow, div_eq_mul_inv]; ac_rfl
    _ = weightedFactorClass e w c ^ (2 * s - t) := by
      rw [hh, ← pow_mul, div_eq_mul_inv, ← pow_sub _ ht]
    _ = _ := by
      rw [weightedFactorClass_eq_external e w c hSym hCube, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      change (LineBundleClass.pullbackHom (Pi.π X i).left _) ^ (2 * s - t) =
        LineBundleClass.pullbackHom (Pi.π X i).left _
      rw [← map_pow, ← pow_mul, weightedAuxiliaryMultidegree, Nat.mul_comm (2 * s - t)]


local notation "V" => (Fin (N + 1) → k)
local notation "H" => homogeneousSubmodule k V
local notation "lin" => _root_.SymmetricAlgebra.ι k V
local notation "b" => Pi.basisFun k (Fin (N + 1))

/-- The pure power of a projective coordinate as an actual homogeneous form. -/
def projectiveCoordinatePower (s : ℕ) (j : Fin (N + 1)) : H s :=
  ⟨lin (b j) ^ s, by
    simpa only [smul_eq_mul, mul_one] using
      SetLike.pow_mem_graded s (ι_mem_homogeneousSubmodule k V (b j))⟩

/-- The actual external tensor of the indicated twists on the original factors. -/
def weightedAuxiliaryExternalLine {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (s t : ℕ) (j : J.toScheme ⟶ P) :
    InvertibleSheaf (∏ᶜ X).left :=
  finTensorLine (n + 1) fun i =>
    (InvertibleSheaf.pullback ((Pi.π X i).left ≫ (e i).left ≫ j)).obj
      (projectiveTwistingLine k N (weightedAuxiliaryMultidegree w s t i))

set_option backward.isDefEq.respectTransparency false in
theorem mk_weightedAuxiliaryExternalLine {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (s t : ℕ) (j : J.toScheme ⟶ P) :
    let c := LineBundleClass.pullback j (LineBundleClass.mk (projectiveTwistingLine k N 1))
    LineBundleClass.mk (weightedAuxiliaryExternalLine e w s t j) =
      ∏ i : Fin (n + 1), LineBundleClass.pullback (Pi.π X i).left
        ((LineBundleClass.pullback (e i).left c) ^ weightedAuxiliaryMultidegree w s t i) := by
  dsimp only [weightedAuxiliaryExternalLine]
  rw [mk_finTensorLine]
  apply Finset.prod_congr rfl
  intro i _
  rw [← LineBundleClass.pullback_mk, mk_projectiveTwistingLine k N
    (weightedAuxiliaryMultidegree w s t i : ℤ), LineBundleClass.pullback_zpow, zpow_natCast,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The plus frame on the varying product consists of products of pure powers
of projective coordinates on the adjacent-sum target. Its tensor products
with auxiliary sections belong to the explicit external multidegree line. -/
theorem exists_weightedAuxiliary_frame {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (s t : ℕ) (ht : t ≤ 2 * s)
    (j : J.toScheme ⟶ P) [IsClosedImmersion j]
    (c : LineBundleClass J.toScheme)
    (hc : c = LineBundleClass.pullback j (LineBundleClass.mk (projectiveTwistingLine k N 1)))
    (hSym : LineBundleClass.pullback (ι[G]).left c = c) (hCube : CubicalLineBundleClass J c) :
    let Y := (∏ᶜ X).left
    let h (i : Fin n) := (weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => G) i).left ≫ j
    let D (i : Fin n) := (InvertibleSheaf.pullback (h i)).obj (projectiveTwistingLine k N s)
    let M := finTensorLine n D
    let frame (a : Fin n → Fin (N + 1)) :=
      finTensorSection n D ⊤ (fun i =>
        restrictedHomogeneousFormSection (h i) (projectiveCoordinatePower s (a i)))
    let E := weightedAuxiliaryExternalLine e w s t j
    ∃ (F : InvertibleSheaf Y) (_isoFM : F.obj ⊗ M.obj ≅ E.obj),
      LineBundleClass.mk F =
        LineBundleClass.pullback (weightedAbelianDifference e w).left
          (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t ∧
      LineBundleClass.mk M = LineBundleClass.pullback (weightedAbelianSum e w).left
        (differenceTargetClass (n := n) c) ^ s ∧
      LineBundleClass.mk E = ∏ i : Fin (n + 1), LineBundleClass.pullback (Pi.π X i).left
        ((LineBundleClass.pullback (e i).left c) ^ weightedAuxiliaryMultidegree w s t i) ∧
      (∀ a y, y ∈ M.obj.nonvanishingLocus (frame a) ↔
        ∀ i, h i y ∈ Proj.basicOpen H (projectiveCoordinatePower (k := k) s (a i)).val) ∧
      (⨆ a, M.obj.nonvanishingLocus (frame a)) = ⊤ := by
  let Y := (∏ᶜ X).left
  let g := weightedAbelianSum e w
  let h (i : Fin n) := (g ≫ Pi.π (fun _ : Fin n => G) i).left ≫ j
  let D (i : Fin n) := (InvertibleSheaf.pullback (h i)).obj (projectiveTwistingLine k N s)
  let p (i : Fin n) (a : Fin (N + 1)) : Γ((D i).obj, ⊤) :=
    restrictedHomogeneousFormSection (h i) (projectiveCoordinatePower s a)
  let M := finTensorLine n D
  let frame (a : Fin n → Fin (N + 1)) := finTensorSection n D ⊤ (fun i => p i (a i))
  have hM := mk_finTensorLine n D
  have hFrame (a : Fin n → Fin (N + 1)) (y : Y) := mem_nonvanishingLocus_finTensorSection n D ⊤ (fun i => p i (a i)) y
  have hFrame' (a) (y : Y) : y ∈ M.obj.nonvanishingLocus (frame a) ↔
      ∀ i, h i y ∈ Proj.basicOpen H (projectiveCoordinatePower (k := k) s (a i)).val := by
    change y ∈ M.obj.nonvanishingLocus (finTensorSection n D ⊤ (fun i => p i (a i))) ↔ _
    rw [hFrame]
    simp only [p, D, nonvanishingLocus_restrictedHomogeneousFormSection, TopologicalSpace.Opens.mem_top, true_and]
    rfl
  have hM' : LineBundleClass.mk M = LineBundleClass.pullback g.left
      (differenceTargetClass (n := n) c) ^ s := by
    rw [hM]
    change _ = (LineBundleClass.pullbackHom g.left
      (∏ i : Fin n, LineBundleClass.pullback (Pi.π (fun _ : Fin n => G) i).left c)) ^ s
    rw [map_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    simp only [D, ← LineBundleClass.pullback_mk]
    rw [mk_projectiveTwistingLine k N (s : ℤ), LineBundleClass.pullback_zpow, zpow_natCast]
    simp only [h, hc, Over.comp_left]
    change _ = (LineBundleClass.pullback g.left
      (LineBundleClass.pullback (Pi.π (fun _ : Fin n => G) i).left
        (LineBundleClass.pullback j (LineBundleClass.mk (projectiveTwistingLine k N 1))))) ^ s
    simp only [LineBundleClass.pullback_comp, Category.assoc]
  obtain ⟨F, hF⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.pullback (weightedAbelianDifference e w).left
      (differenceTargetClass (n := n) c) ^ s / weightedFactorClass e w c ^ t)
  let E := weightedAuxiliaryExternalLine e w s t j
  have hE : LineBundleClass.mk E = ∏ i : Fin (n + 1), LineBundleClass.pullback (Pi.π X i).left
      ((LineBundleClass.pullback (e i).left c) ^ weightedAuxiliaryMultidegree w s t i) :=
    hc.symm ▸ mk_weightedAuxiliaryExternalLine e w s t j
  have hFE : LineBundleClass.mk (F.tensorProduct M) = LineBundleClass.mk E := by
    rw [LineBundleClass.mk_tensorProduct, hF, hM', hE]
    exact auxiliary_mul_sumFrame_class e w s t ht c hSym hCube
  obtain ⟨isoE⟩ := LineBundleClass.mk_eq_mk_iff.mp hFE
  refine ⟨F, (InvertibleSheaf.tensorProductObjIso F M).symm ≪≫ isoE, hF, hM', hE, hFrame', ?_⟩
  · apply top_unique
    intro y _
    have hCover : (⨆ a : Fin (N + 1), Proj.basicOpen H (lin (b a))) = ⊤ :=
      iSup_basicOpen_ι_eq_top k V b (Module.Basis.span_eq b)
    have hh (i : Fin n) : ∃ a : Fin (N + 1), h i y ∈
        Proj.basicOpen H (projectiveCoordinatePower (k := k) s a).val := by
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (hCover.symm ▸ TopologicalSpace.Opens.mem_top (h i y))
      exact ⟨a, Proj.le_basicOpen_pow H (lin (b a)) s ha⟩
    choose a ha using hh
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, (hFrame' a y).mpr ha⟩

end
end GonalityDensity

#print axioms GonalityDensity.mem_nonvanishingLocus_finTensorSection
#print axioms GonalityDensity.finTensorSection_restrict
#print axioms GonalityDensity.auxiliary_mul_sumFrame_class
#print axioms GonalityDensity.exists_weightedAuxiliary_frame

#print axioms GonalityDensity.sectionRatio_finTensorSection
