import DensityMordellLangExternalSections
import DensityCubeProductCech
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import Mathlib.RingTheory.Flat.Basic

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of global sections along a morphism over the coefficient field. -/
def globalSectionPullbackLinear {X Z : Scheme.{u}} [X.Over B] [Z.Over B]
    (p : Z ⟶ X) [p.IsOver B] (M : X.Modules) :
    Γ(M, ⊤) →ₗ[k] Γ((Scheme.Modules.pullback p).obj M, ⊤) where
  toFun := p.pullbackSections M ⊤
  map_add' := map_add _
  map_smul' c s := by
    rw [base_smul_globalSections, base_smul_globalSections, map_smulₛₗ]
    congr 1
    have hh := app_baseRingToStructurePresheaf k p (⊤ : X.Opens) c
    change p.app (⊤ : X.Opens)
      (((X.baseRingToStructurePresheaf k).app (op (⊤ : X.Opens))) c) =
        ((Z.baseRingToStructurePresheaf k).app (op (⊤ : Z.Opens))) c at hh
    rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top] at hh
    exact hh

set_option backward.isDefEq.respectTransparency false in
/-- The canonical external tensor map on global sections. -/
def externalTensorSectionLinear {X Y Z : Scheme.{u}} [X.Over B] [Y.Over B] [Z.Over B]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver B] [q.IsOver B]
    (M : X.Modules) (L : Y.Modules) :
    Γ(M, ⊤) ⊗[k] Γ(L, ⊤) →ₗ[k]
      Γ((Scheme.Modules.pullback p).obj M ⊗ (Scheme.Modules.pullback q).obj L, ⊤) := by
  let E := (Scheme.Modules.pullback p).obj M
  let F := (Scheme.Modules.pullback q).obj L
  let P := globalSectionPullbackLinear (k := k) p M
  let Q := globalSectionPullbackLinear (k := k) q L
  let f (t : Γ(L, ⊤)) : Γ(M, ⊤) →ₗ[k] Γ(E ⊗ F, ⊤) :=
    { toFun := fun s => E.tmulRight (Q t) (P s)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c s => by
        rw [LinearMap.map_smul]
        simp only [base_smul_globalSections, LinearMap.map_smul, RingHom.id_apply] }
  let g : Γ(L, ⊤) →ₗ[k] Γ(M, ⊤) →ₗ[k] Γ(E ⊗ F, ⊤) :=
    { toFun := f
      map_add' := fun x y => by
        ext t
        change E.tmulRight (Q (x + y)) (P t) = E.tmulRight (Q x) (P t) +
          E.tmulRight (Q y) (P t)
        rw [map_add, tmulRight_add]
      map_smul' := fun c x => by
        ext t
        change E.tmulRight (Q (c • x)) (P t) = c • E.tmulRight (Q x) (P t)
        rw [LinearMap.map_smul]
        simp only [base_smul_globalSections, tmulRight_smul] }
  exact TensorProduct.lift g.flip

@[simp]
theorem externalTensorSectionLinear_tmul {X Y Z : Scheme.{u}} [X.Over B] [Y.Over B] [Z.Over B]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver B] [q.IsOver B]
    (M : X.Modules) (L : Y.Modules) (s : Γ(M, ⊤)) (t : Γ(L, ⊤)) :
    externalTensorSectionLinear (k := k) p q M L (s ⊗ₜ[k] t) =
      ((Scheme.Modules.pullback p).obj M).tmulRight
        (q.pullbackSections L ⊤ t) (p.pullbackSections M ⊤ s) := by
  rw [externalTensorSectionLinear, TensorProduct.lift.tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def globalSectionChartCoordinates {X : Scheme.{u}} [X.Over B]
    (M : X.Modules) {U V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : U ⟶ V) :
    Γ(M, ⊤) →ₗ[k] AlgebraicGeometry.Cube.Sec (X ↘ B) U where
  toFun p := trivializationCoordinate M t i (M.presheaf.map U.leTop.op p)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r p := by
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      presheaf_map_baseRingToStructurePresheaf_smul, LinearEquiv.map_smul]
    change ((X.baseRingToStructurePresheaf k).app (op U)).hom r *
      trivializationCoordinate M t i (M.presheaf.map U.leTop.op p) = _
    rw [Algebra.smul_def, AlgebraicGeometry.Cube.algebraMap_sec]
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem injective_globalSectionChartCoordinates {X : Scheme.{u}} [X.Over B]
    [IsIntegral X] (M : InvertibleSheaf X) {U V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.obj.over V) (i : U ⟶ V)
    (hu : genericPoint X ∈ U) :
    Function.Injective (globalSectionChartCoordinates (k := k) M.obj t i) := by
  intro s t' he
  have hh := (trivializationCoordinate M.obj t i).injective he
  apply M.germ_injective_of_isIntegral (genericPoint X) (Opens.mem_top _)
  have hg := congrArg (M.obj.presheaf.germ U (genericPoint X) hu) hh
  rwa [M.obj.presheaf.germ_res_apply, M.obj.presheaf.germ_res_apply] at hg

set_option backward.isDefEq.respectTransparency false in
private theorem chartCoordinates_smul_generator {X : Scheme.{u}} [X.Over B]
    (M : X.Modules) {U V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : U ⟶ V)
    (x : Γ(M, ⊤)) :
    (show Γ(X, U) from globalSectionChartCoordinates (k := k) M t i x) • (trivializationCoordinate M t i).symm 1 =
      M.presheaf.map U.leTop.op x := by
  apply (trivializationCoordinate M t i).injective
  simp [globalSectionChartCoordinates, smul_eq_mul]


set_option backward.isDefEq.respectTransparency false in
private theorem chartGenerator_nonvanishing {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U V : X.Opens} (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V)
    (i : U ⟶ V) :
    M.nonvanishingLocus ((trivializationCoordinate M t i).symm 1) = U := by
  rw [nonvanishingLocus_eq_basicOpen t i, LinearEquiv.apply_symm_apply, Scheme.basicOpen_one]

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_globalPullback_eq_chartCoordinate {X Z : Scheme.{u}}
    [X.Over B] [Z.Over B] (p : Z ⟶ X) (M : X.Modules)
    {U V : X.Opens} (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V)
    (i : U ⟶ V) {W : Z.Opens} (hW : W ≤ p ⁻¹ᵁ U) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map W.leTop.op (p.pullbackSections M ⊤ x) =
      p.appLE U W hW (globalSectionChartCoordinates (k := k) M t i x) •
        p.pullbackSectionsLE M U W hW ((trivializationCoordinate M t i).symm 1) := by
  let hTop : (⊤ : Z.Opens) ≤ p ⁻¹ᵁ (⊤ : X.Opens) := by simp
  rw [← Scheme.Hom.pullbackSectionsLE_top,
    p.presheaf_map_pullbackSectionsLE M ⊤ ⊤ hTop W.leTop,
    ← p.pullbackSectionsLE_map M ⊤ W (W.leTop.le.trans hTop) U.leTop hW,
    ← chartCoordinates_smul_generator (k := k) M t i x, map_smulₛₗ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The actual map from tensors of sections is injective, as seen on
one affine product chart about the generic point of each integral factor. -/
theorem injective_externalTensorSectionLinear_of_integral {X Y Z : Scheme.{u}}
    [X.Over B] [Y.Over B] [Z.Over B] [IsIntegral X] [IsIntegral Y]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver B] [q.IsOver B]
    (h : IsPullback p q (X ↘ B) (Y ↘ B)) (M : InvertibleSheaf X) (L : InvertibleSheaf Y) :
    Function.Injective (externalTensorSectionLinear (k := k) p q M.obj L.obj) := by
  obtain ⟨V₁, t₁, hv₁⟩ := exists_mem_trivialization M.obj (genericPoint X)
  obtain ⟨V₂, t₂, hv₂⟩ := exists_mem_trivialization L.obj (genericPoint Y)
  obtain ⟨U, hU, hu, huV⟩ := exists_isAffineOpen_mem_and_subset hv₁
  obtain ⟨V, hV, hv, hvV⟩ := exists_isAffineOpen_mem_and_subset hv₂
  let i := homOfLE huV
  let j := homOfLE hvV
  let A := globalSectionChartCoordinates (k := k) M.obj t₁ i
  let C := globalSectionChartCoordinates (k := k) L.obj t₂ j
  let a := (trivializationCoordinate M.obj t₁ i).symm 1
  let c := (trivializationCoordinate L.obj t₂ j).symm 1
  let W := AlgebraicGeometry.Cube.box p q U V
  let hp : W ≤ p ⁻¹ᵁ U := AlgebraicGeometry.Cube.box_le_fst p q U V
  let hq : W ≤ q ⁻¹ᵁ V := AlgebraicGeometry.Cube.box_le_snd p q U V
  let E := (Scheme.Modules.pullback p).obj M.obj
  let F := (Scheme.Modules.pullback q).obj L.obj
  let ae := p.pullbackSectionsLE M.obj U W hp a
  let cf := q.pullbackSectionsLE L.obj V W hq c
  let b := E.tmulRight cf ae
  let K := AlgebraicGeometry.Cube.kunneth h.w U V W le_rfl
  have ha : E.nonvanishingLocus ae = W := by
    change E.nonvanishingLocus (p.pullbackSectionsLE M.obj U W hp a) = W
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, chartGenerator_nonvanishing, inf_eq_left.mpr hp]
  have hc : F.nonvanishingLocus cf = W := by
    change F.nonvanishingLocus (q.pullbackSectionsLE L.obj V W hq c) = W
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, chartGenerator_nonvanishing, inf_eq_left.mpr hq]
  have hb : (E ⊗ F).nonvanishingLocus b = W := by
    dsimp only [b]
    rw [nonvanishingLocus_tmulRight, ha, hc, inf_idem]
  have hK : Function.Injective K :=
    (AlgebraicGeometry.Cube.kunneth_bijective h hU hV W rfl).injective
  have hChart : Function.Injective (fun z => K ((TensorProduct.map A C) z)) :=
    hK.comp (TensorProduct.map_injective_of_flat_flat A C
      (injective_globalSectionChartCoordinates (k := k) M t₁ i hu)
      (injective_globalSectionChartCoordinates (k := k) L t₂ j hv))
  let T := externalTensorSectionLinear (k := k) p q M.obj L.obj
  have hLoc (z : Γ(M.obj, ⊤) ⊗[k] Γ(L.obj, ⊤)) :
      (E ⊗ F).presheaf.map W.leTop.op (T z) =
        (show Γ(Z, W) from K ((TensorProduct.map A C) z)) • b := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add, map_add]
      exact (add_smul _ _ _).symm
    | tmul x y =>
      let xp : Γ(E, (⊤ : Z.Opens)) := p.pullbackSections M.obj ⊤ x
      let yq : Γ(F, (⊤ : Z.Opens)) := q.pullbackSections L.obj ⊤ y
      have ht : T (x ⊗ₜ[k] y) = E.tmulRight yq xp :=
        externalTensorSectionLinear_tmul (k := k) p q M.obj L.obj x y
      have hx : E.presheaf.map W.leTop.op xp = p.appLE U W hp (A x) • ae :=
        restrict_globalPullback_eq_chartCoordinate (k := k) p M.obj t₁ i hp x
      have hy : F.presheaf.map W.leTop.op yq = q.appLE V W hq (C y) • cf :=
        restrict_globalPullback_eq_chartCoordinate (k := k) q L.obj t₂ j hq y
      rw [ht]
      refine (map_tmulRight E W.leTop yq xp).trans ?_
      rw [hx, hy, tmulRight_smul, LinearMap.map_smul, smul_smul, TensorProduct.map_tmul]
      change _ = (show Γ(Z,W) from K (A x ⊗ₜ[k] C y)) • _
      have hh := AlgebraicGeometry.Cube.kunneth_tmul h.w U V W le_rfl (A x) (C y)
      have hr : (show Γ(Z,W) from K (A x ⊗ₜ[k] C y)) =
          p.appLE U W hp (A x) * q.appLE V W hq (C y) := hh
      rw [hr, mul_comm]
  intro x y he
  apply hChart
  refine (injective_smul_of_le_nonvanishingLocus
    (show W ≤ (E ⊗ F).nonvanishingLocus b from hb.ge)) ?_
  exact (hLoc x).symm.trans ((congrArg ((E ⊗ F).presheaf.map W.leTop.op) he).trans (hLoc y))

set_option backward.isDefEq.respectTransparency false in
/-- The actual external multiplication map gives the section Künneth
isomorphism for integral projective factors over the ground field. -/
theorem bijective_externalTensorSectionLinear_of_integral_projective
    {X Y Z : Scheme.{u}} [X.Over B] [Y.Over B] [Z.Over B] [IsIntegral X] [IsIntegral Y]
    [X.IsProjectiveOver k] [Y.IsProjectiveOver k] [Z.IsProjectiveOver k]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver B] [q.IsOver B]
    (h : IsPullback p q (X ↘ B) (Y ↘ B)) (M : InvertibleSheaf X) (L : InvertibleSheaf Y) :
    Function.Bijective (externalTensorSectionLinear (k := k) p q M.obj L.obj) := by
  let P := (InvertibleSheaf.pullback p).obj M
  let Q := (InvertibleSheaf.pullback q).obj L
  let E := P.tensorProduct Q
  let i := InvertibleSheaf.tensorProductObjIso P Q
  let eM := cohomologyZeroBaseLinearEquiv k X M.obj
  let eL := cohomologyZeroBaseLinearEquiv k Y L.obj
  let eE := (cohomologyBaseLinearEquivOfIso k i 0).trans
    (cohomologyZeroBaseLinearEquiv k Z (P.obj ⊗ Q.obj))
  have : Module.Finite k Γ(M.obj, ⊤) := Module.Finite.equiv eM
  have : Module.Finite k Γ(L.obj, ⊤) := Module.Finite.equiv eL
  have : Module.Finite k Γ(P.obj ⊗ Q.obj, ⊤) := Module.Finite.equiv eE
  have hD := lineBundleSectionFinrank_external_mul k p q h M L
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct,
    lineBundleSectionFinrank_mk, lineBundleSectionFinrank_mk, lineBundleSectionFinrank_mk] at hD
  have hD' : Module.finrank k (Γ(M.obj, ⊤) ⊗[k] Γ(L.obj, ⊤)) =
      Module.finrank k Γ(P.obj ⊗ Q.obj, ⊤) := by
    rw [Module.finrank_tensorProduct, ← eM.finrank_eq, ← eL.finrank_eq, ← eE.finrank_eq]
    exact hD.symm
  have hinj := injective_externalTensorSectionLinear_of_integral p q h M L
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hD').mp hinj⟩


set_option backward.isDefEq.respectTransparency false in
/-- Spanning families on the factors give a spanning family of actual external
products. -/
theorem span_externalTensorSections_of_spanning {X Y Z : Scheme.{u}}
    [X.Over B] [Y.Over B] [Z.Over B] [IsIntegral X] [IsIntegral Y]
    [X.IsProjectiveOver k] [Y.IsProjectiveOver k] [Z.IsProjectiveOver k]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver B] [q.IsOver B]
    (h : IsPullback p q (X ↘ B) (Y ↘ B)) (M : InvertibleSheaf X) (L : InvertibleSheaf Y)
    {I J : Type*} (s : I → Γ(M.obj, ⊤)) (t : J → Γ(L.obj, ⊤))
    (hs : Submodule.span k (Set.range s) = ⊤) (ht : Submodule.span k (Set.range t) = ⊤) :
    let T := externalTensorSectionLinear (k := k) p q M.obj L.obj
    Submodule.span k (Set.range (fun ij : I × J => T (s ij.1 ⊗ₜ[k] t ij.2))) = ⊤ := by
  let T := externalTensorSectionLinear (k := k) p q M.obj L.obj
  let S := Submodule.span k (Set.range (fun ij : I × J => T (s ij.1 ⊗ₜ[k] t ij.2)))
  have hb (i : I) (y : Γ(L.obj, ⊤)) : T (s i ⊗ₜ[k] y) ∈ S := by
    have hh : y ∈ Submodule.span k (Set.range t) := ht.symm ▸ Submodule.mem_top
    induction hh using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨j, rfl⟩ := hj
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add, map_add]
      exact S.add_mem hx hy
    | smul a y _ hy =>
      rw [TensorProduct.tmul_smul, LinearMap.map_smul]
      exact S.smul_mem a hy
  have ha (x : Γ(M.obj, ⊤)) (y : Γ(L.obj, ⊤)) : T (x ⊗ₜ[k] y) ∈ S := by
    have hh : x ∈ Submodule.span k (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hh using Submodule.span_induction with
    | mem i hi =>
      obtain ⟨i, rfl⟩ := hi
      exact hb i y
    | zero => simp
    | add x y' _ _ hx hy =>
      rw [TensorProduct.add_tmul, map_add]
      exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [← TensorProduct.smul_tmul', LinearMap.map_smul]
      exact S.smul_mem a hx
  apply top_unique
  intro z hTop
  clear hTop
  obtain ⟨v, rfl⟩ := (bijective_externalTensorSectionLinear_of_integral_projective
    p q h M L).surjective z
  change T v ∈ S
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact ha x y
  | add x y hx hy =>
    rw [map_add]
    exact S.add_mem hx hy

end
end GonalityDensity

#print axioms GonalityDensity.externalTensorSectionLinear_tmul
#print axioms GonalityDensity.injective_externalTensorSectionLinear_of_integral
#print axioms GonalityDensity.bijective_externalTensorSectionLinear_of_integral_projective
#print axioms GonalityDensity.span_externalTensorSections_of_spanning
