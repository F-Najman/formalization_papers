import Theorem12ArithmeticFullPrincipal
import Theorem12ArithmeticFullComplexComponents
import Theorem12OpenSpecializationSchemeDescent

/-! # The complex fibre of an arithmetic principal component -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaPrincipalMass IgusaFullLevelUniversal IgusaTameComponents
open Theorem12.OpenSpecialization

namespace TheoremTwelve.ArithmeticFull

noncomputable section

private theorem isOpenImmersion_of_iso_comp {A B C D : Scheme} (a : A ≅ B) (b : C ≅ D)
    (j : B ⟶ C) [IsOpenImmersion j] : IsOpenImmersion (a.hom ≫ j ≫ b.hom) :=
  IsOpenImmersion.comp a.hom (j ≫ b.hom)

private theorem isClopen_range_of_iso_comp {A B C D : Scheme} (a : A ≅ B) (b : C ≅ D)
    (j : B ⟶ C) [IsOpenImmersion j] [IsClosedImmersion j] :
    IsClopen (Set.range (a.hom ≫ j ≫ b.hom)) := by
  let i := a.hom ≫ j ≫ b.hom
  have : IsOpenImmersion i := isOpenImmersion_of_iso_comp a b j
  have : IsClosedImmersion i := IsClosedImmersion.comp a.hom (j ≫ b.hom)
  exact ⟨i.isClosedMap.isClosed_range, i.isOpenMap.isOpen_range⟩

private theorem complex_gonality_eq_of_iso {A B : Scheme} [IsIntegral A] [IsIntegral B]
    [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))] (e : A ≅ B)
    (he : e.hom.IsOver (Spec (.of ℂ))) :
    gonality ℂ A.functionField = gonality ℂ B.functionField := by
  let _ := he
  let eField := AlgEquiv.ofRingEquiv (f := e.hom.functionFieldEquiv)
    (e.hom.functionFieldMap_algebraMap ℂ)
  exact eField.gonality_eq.symm

private theorem complex_gonality_eq_of_clopen_immersion {Y : Scheme} [IsIntegral Y]
    [Y.Over (Spec (.of ℂ))] {N : ℕ} [NeZero N] (h4 : 4 ≤ N) (hN : (N : ℂ) ≠ 0)
    (i : Y ⟶ fullLevelScheme ℂ N) [IsOpenImmersion i] (hi : IsClopen (Set.range i))
    (ho : i ≫ (fullLevelSchemeOver ℂ N hN ((by decide : 3 ≤ 4).trans h4)).hom =
      Y ↘ Spec (.of ℂ)) (z : fullLevelScheme ℂ N) :
    gonality ℂ Y.functionField = gonality ℂ (Theorem12.complexPrincipalComponent h4 z).functionField := by
  let w := i (genericPoint Y)
  have hiMem : w ∈ Set.range i := ⟨genericPoint Y, rfl⟩
  have hiRange : Set.range i = connectedComponent w :=
    (isPreconnected_range i.continuous).subset_connectedComponent hiMem |>.antisymm
      (hi.connectedComponent_subset hiMem)
  let h3 : 3 ≤ N := (by decide : 3 ≤ 4).trans h4
  let j : Theorem12.complexPrincipalComponent h4 w ⟶ fullLevelScheme ℂ N :=
    componentInclusion ℂ N hN h3 w
  have hjRange : Set.range j = connectedComponent w := by
    change Set.range (componentOpen ℂ N hN h3 w).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe]
  let e : Y ≅ Theorem12.complexPrincipalComponent h4 w :=
    IsOpenImmersion.isoOfRangeEq i j (hiRange.trans hjRange.symm)
  let m : fullLevelScheme ℂ N ⟶ Spec (.of ℂ) := (fullLevelSchemeOver ℂ N hN h3).hom
  have heq : e.hom ≫ j = i := IsOpenImmersion.isoOfRangeEq_hom_fac i j _
  have hOver : e.hom.IsOver (Spec (.of ℂ)) := ⟨by
    change e.hom ≫ j ≫ m = Y ↘ Spec (.of ℂ)
    rw [← Category.assoc, heq]
    exact ho⟩
  exact (complex_gonality_eq_of_iso e hOver).trans
    (Theorem12.complexPrincipalComponent_gonality_eq h4 w z)

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R ℂ] [Algebra (FractionRing R) ℂ] [IsScalarTower R (FractionRing R) ℂ]
variable (N : ℕ) [NeZero N] (hu : IsUnit (N : R)) (h4 : 4 ≤ N)

local notation "K" => FractionRing R
local notation "f₀" => EllObj.structureMap (arithmeticFamily R N hu h4)
local notation "t" => Spec.algebraMap R ℂ

private abbrev arithmeticComponentStructure (x : (arithmeticFamily R N hu h4).base) :=
  let : Smooth f₀ := arithmeticFamily_smooth R N hu h4
  totalStructure f₀ x

private abbrev arithmeticGenericFibre (x : (arithmeticFamily R N hu h4).base) :=
  genericFiber R K (arithmeticComponentStructure R N hu h4 x)

/-- The complex extension of the geometrically integral generic fibre of an arithmetic
component has the same gonality as every complex full-level component. -/
theorem arithmeticGeneric_extendConstants_complex_gonality_eq (x : (arithmeticFamily R N hu h4).base)
    (hgi : GeometricallyIntegral (arithmeticGenericFibre R N hu h4 x).hom)
    (z : fullLevelScheme ℂ N) :
    let G := arithmeticGenericFibre R N hu h4 x
    letI : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
    letI : GeometricallyIntegral (G.left ↘ Spec (.of K)) := hgi
    gonality ℂ (extendConstants (k := K) G.left ℂ).functionField =
      gonality ℂ (Theorem12.complexPrincipalComponent h4 z).functionField := by
  let : Smooth f₀ := arithmeticFamily_smooth R N hu h4
  let g := arithmeticComponentStructure R N hu h4 x
  let G := arithmeticGenericFibre R N hu h4 x
  let gg := G.hom
  let : G.left.Over (Spec (.of K)) := ⟨gg⟩
  let : GeometricallyIntegral (G.left ↘ Spec (.of K)) := hgi
  let Y := extendConstants (k := K) G.left ℂ
  let : IsIntegral Y := extendConstants_isIntegral (k := K) G.left ℂ
  let eTower : Y ≅ pullback g t := genericFiberTowerIso R K ℂ g
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let h3 : 3 ≤ N := (by decide : 3 ≤ 4).trans h4
  let eFull : pullback f₀ t ≅ fullLevelScheme ℂ N := fieldIso N (affineLevel_nonzero N hu) t hN h3
  let i₀ : pullback g t ⟶ pullback f₀ t := changedComponentInclusion f₀ t x
  have : IsOpenImmersion i₀ := changedComponentInclusion_open f₀ t x
  have : IsClosedImmersion i₀ := changedComponentInclusion_closed f₀ t x
  let i : Y ⟶ fullLevelScheme ℂ N := eTower.hom ≫ i₀ ≫ eFull.hom
  have : IsOpenImmersion i := isOpenImmersion_of_iso_comp eTower eFull i₀
  let m : fullLevelScheme ℂ N ⟶ Spec (.of ℂ) := (fullLevelSchemeOver ℂ N hN h3).hom
  have hFull : eFull.hom ≫ m = pullback.snd f₀ t :=
    fieldIso_over N (affineLevel_nonzero N hu) t hN h3
  have hChanged : changedComponentInclusion f₀ t x ≫ pullback.snd f₀ t = pullback.snd g t :=
    changedComponentInclusion_over f₀ t x
  have hTower : eTower.hom ≫ pullback.snd g t = pullback.snd gg (Spec.algebraMap K ℂ) :=
    genericFiberTowerIso_hom_hom R K ℂ g
  have hOver : i ≫ m = Y ↘ Spec (.of ℂ) := by
    change (eTower.hom ≫ changedComponentInclusion f₀ t x ≫ eFull.hom) ≫ m =
      pullback.snd gg (Spec.algebraMap K ℂ)
    simp only [Category.assoc, hFull, hChanged, hTower]
    rfl
  have hClopen : IsClopen (Set.range i) := isClopen_range_of_iso_comp eTower eFull i₀
  exact complex_gonality_eq_of_clopen_immersion (Y := Y) h4 hN i hClopen hOver z

#print axioms arithmeticGeneric_extendConstants_complex_gonality_eq

end

end TheoremTwelve.ArithmeticFull
