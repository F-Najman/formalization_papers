import DensityMordellLangAuxiliaryFrameCharts

open AlgebraicGeometry HomogeneousLocalization
open TauCeti.SymmetricAlgebra
open scoped BigOperators

namespace GonalityDensity
universe u

variable {k : Type u} [Field k] {N : ℕ}

private theorem multiset_prod_localization_coordinate {A α : Type*} [CommRing A]
    (x : α → A) (c : A) (s : Multiset α) :
    (s.map (fun i => Localization.mk (x i) (⟨c,⟨1,pow_one c⟩⟩ : Submonoid.powers c))).prod =
      Localization.mk ((s.map x).prod) (⟨c^s.card,⟨s.card,rfl⟩⟩ : Submonoid.powers c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Localization.mk_mul,
      Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    congr 1
    apply Subtype.ext
    exact (pow_succ' c s.card).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The selected projective monomial is the literal product of normalized
degree-one coordinate functions on the actual affine chart. -/
theorem homogeneousFormChartRatio_monomialWord
    (c : Fin (N+1)) (d : ℕ) (s : Sym (Fin (N+1)) d) :
    homogeneousFormChartRatio (k := k) c
      (((Pi.basisFun k (Fin (N+1))).symmetricAlgebraHomogeneous d) s) =
      ((s : Multiset (Fin (N+1))).map (fun i => homogeneousFormChartRatio (k := k) c
        (projectiveCoordinatePower 1 i))).prod := by
  let V := Fin (N+1) → k
  let H := homogeneousSubmodule k V
  let b := Pi.basisFun k (Fin (N+1))
  let x (i : Fin (N+1)) := _root_.SymmetricAlgebra.ι k V (b i)
  have hc : x c ∈ H 1 := ι_mem_homogeneousSubmodule k V _
  let M := (s : Multiset (Fin (N+1)))
  let f (i : Fin (N+1)) : Away H (x c) :=
    Away.mk H hc 1 (x i) (by simpa only [one_nsmul] using ι_mem_homogeneousSubmodule k V (b i))
  have hmap (i : Fin (N+1)) : homogeneousFormChartRatio (k := k) c
      (projectiveCoordinatePower 1 i) = Proj.awayToSection H (x c) (f i) := by
    unfold homogeneousFormChartRatio
    congr 2
    exact pow_one _
  change _ = (M.map _).prod
  simp_rw [hmap]
  change _ = (M.map (fun i => (Proj.awayToSection H (x c)).hom (f i))).prod
  rw [show (M.map (fun i => (Proj.awayToSection H (x c)).hom (f i))).prod =
      (Proj.awayToSection H (x c)).hom (M.map f).prod by rw [map_multiset_prod, Multiset.map_map]; rfl]
  unfold homogeneousFormChartRatio
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  change Localization.mk _ _ =
    algebraMap (Away H (x c)) (Localization (Submonoid.powers (x c))) (M.map f).prod
  rw [map_multiset_prod, Multiset.map_map]
  change Localization.mk _ _ = (M.map (fun i => (f i).val)).prod
  have hf (i : Fin (N+1)) : (f i).val =
      Localization.mk (x i) (⟨x c,⟨1,pow_one _⟩⟩ : Submonoid.powers (x c)) := by
    dsimp only [f]
    rw [Away.val_mk]
    congr 1
    exact Subtype.ext (pow_one _)
  simp_rw [hf]
  rw [multiset_prod_localization_coordinate, Module.Basis.coe_symmetricAlgebraHomogeneous_apply]
  congr 1
  exact Subtype.ext (congrArg (fun n => x c ^ n) s.property.symm)

end GonalityDensity

#print axioms GonalityDensity.homogeneousFormChartRatio_monomialWord
