import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents

/-! # Realizing a finite image of a divisor as a Cartier support -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Order
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X Y : Scheme.{u}}

/-- Every point of a Cartier support on an integral locally Noetherian scheme specializes
from a codimension-one point of that support. -/
theorem exists_codimOne_mem_support_specializes [IsIntegral X] [IsLocallyNoetherian X]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) {x : X} (hx : x ∈ D.support) :
    ∃ y ∈ D.support, coheight y = 1 ∧ y ⤳ x := by
  obtain ⟨W, hW, i, hImm, ⟨z, rfl⟩, a, ha, hEq⟩ :=
    (isEffectiveCartier_iff_exists_isOpenImmersion D).mp hD x
  have : Nonempty W := ⟨z⟩
  have hIntegral : IsIntegral W := isIntegral_of_isOpenImmersion i
  have hNoeth : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion i
  have hSupport (w : W) : i w ∈ D.support ↔ w ∈ W.zeroLocus {a} := by
    change w ∈ D.support.preimage i.continuous ↔ _
    rw [← support_comap, hEq]
    change w ∈ (↑(ofIdealTop (Ideal.span {a})).support : Set W) ↔ _
    rw [coe_support_ofIdealTop, Scheme.zeroLocus_span]
  have ha0 : a ≠ 0 := by
    intro hzero
    apply (one_ne_zero : (1 : Γ(W, ⊤)) ≠ 0)
    apply ha
    simp [hzero]
  obtain ⟨w, hw, hwz⟩ := W.exists_maximal_mem_zeroLocus_specializes ((hSupport z).mp hx)
  exact ⟨i w, (hSupport w).mpr hw.prop, (coheight_eq_of_isOpenImmersion i).trans
    (W.coheight_eq_one_of_maximal_mem_zeroLocus ha0 hw), hwz.map i.continuous⟩

/-- A Cartier support on an integral Noetherian scheme is a finite union of closures of
codimension-one points. -/
theorem exists_finite_codimOne_union_of_cartier_support [IsIntegral X] [IsNoetherian X]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    ∃ (I : Type u) (_ : Fintype I) (x : I → X),
      (∀ i, coheight (x i) = 1) ∧ (D.support : Set X) = ⋃ i, closure {x i} := by
  classical
  let T := (D.support : Set X)
  have hT : IsClosed T := D.support.isClosed
  have : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  let I := genericPoints T
  have hI : Set.Finite I := genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  let _ : Fintype I := hI.fintype
  let x : I → X := fun i ↦ i.val.val
  refine ⟨I, inferInstance, x, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, hcodim, hs⟩ := exists_codimOne_mem_support_specializes hD i.val.property
    let y' : T := ⟨y, hy⟩
    have hs' : y' ⤳ i.val := (subtype_specializes_iff _ _).mpr hs
    let C := genericPoints.component i
    have hgen : IsGenericPoint i.val (C : Set T) := genericPoints.isGenericPoint i
    have hle : (C : Set T) ⊆ closure {y'} := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.mpr hs'.mem_closure) isClosed_closure
    have hless : closure ({y'} : Set T) ⊆ C :=
      C.property.2 isIrreducible_singleton.closure hle
    have hs'' : i.val ⤳ y' := hgen.specializes (hless (subset_closure (Set.mem_singleton _)))
    have he := congrArg Subtype.val ((hs'.antisymm hs'').eq)
    change coheight (i.val.val : X) = 1
    rw [← he]
    exact hcodim
  · refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦
        closure_minimal (Set.singleton_subset_iff.mpr i.val.property) hT)
    intro y hy
    let y' : T := ⟨y, hy⟩
    let C : irreducibleComponents T :=
      ⟨irreducibleComponent y', irreducibleComponent_mem_irreducibleComponents y'⟩
    let i : I := genericPoints.ofComponent C
    have hs : i.val ⤳ y' := (genericPoints.isGenericPoint_ofComponent C).specializes
      mem_irreducibleComponent
    exact Set.mem_iUnion.mpr ⟨i, (hs.map continuous_subtypeVal).mem_closure⟩

/-- The image of a Cartier support along a finite dominant map of integral schemes, with target
locally factorial and of finite type over a field, is itself the support of a Cartier divisor. -/
theorem exists_cartier_support_eq_finite_image [IsIntegral X] [IsNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    {k : Type u} [Field k] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (q : X ⟶ Y) [IsFinite q] [IsSchemeTheoreticallyDominant q]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    ∃ E : Y.IdealSheafData, E.IsEffectiveCartier ∧ (E.support : Set Y) = q '' (D.support : Set X) := by
  classical
  obtain ⟨I, hI, x, hx, hSUP⟩ := exists_finite_codimOne_union_of_cartier_support hD
  let E (i : I) : Y.IdealSheafData := vanishingIdeal ⟨closure {q (x i)}, isClosed_closure⟩
  have hcodim (i : I) : coheight (q (x i)) = 1 := q.coheight_apply_eq_one k g (x i) (hx i)
  have hE (i : I) : (E i).IsEffectiveCartier :=
    isEffectiveCartier_vanishingIdeal_closure_singleton (hcodim i)
  refine ⟨∏ i, E i, isEffectiveCartier_prod (fun i _ ↦ hE i), ?_⟩
  rw [coe_support_prod, hSUP, Set.image_iUnion]
  apply Set.iUnion_congr
  intro i
  change ((vanishingIdeal (X := Y) ⟨closure {q (x i)}, isClosed_closure⟩).support : Set Y) = _
  rw [coe_support_vanishingIdeal, Closeds.coe_mk, ← q.isClosedMap.closure_image_eq_of_continuous q.continuous,
    Set.image_singleton]

#print axioms exists_codimOne_mem_support_specializes
#print axioms exists_finite_codimOne_union_of_cartier_support
#print axioms exists_cartier_support_eq_finite_image

end
end GonalityDensity
