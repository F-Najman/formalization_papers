import ModularCanonicalDensityModel

/-!
# The sporadic-point endpoint on the canonical modular curves over the rationals
-/

open AlgebraicGeometry CategoryTheory Limits
open RationalYOneCompactification GonalityIsogenyClass SporadicIsogenyDescent

namespace NajmanSupersingular.YOneModel

noncomputable section

/-- The density theorem gives the paper's sporadic points on the actual generic fibres of the
three-local canonical modular curves, with the rational fine markings and the same degree
and geometric (j)-invariant conclusions. -/
theorem theorem15_sporadic_on_canonicalThreeModels
    (hDensity : ∀ k, SporadicLifts.DensityBound (densityModularThreeGenericStructure k)
      (684 * (3 * 4 ^ k)) 96) :
    ∃ a : ℕ → SexticClosure, Function.Injective a ∧ (∀ k, a k ≠ -9317) ∧
      (∀ k, IsIn1225b2IsogenyClass (a k)) ∧ ∀ k,
        ∃ (x : densityModularThreeGeneric k) (f : Spec (.of SexticClosure) ⟶ rationalYOne (level k)),
          SporadicLifts.IsSporadic (densityModularThreeGenericStructure k) x ∧
          (densityModularThreeGenericStructure k).residueDegree x ≤ 6 * 3 * 4 ^ k ∧
          (f ≫ densityModularThreeGenericOpen k) (IsLocalRing.closedPoint SexticClosure) = x ∧
          rationalYOneJValue f = a k := by
  have hFiniteType (k : ℕ) : LocallyOfFiniteType (densityModularThreeGenericStructure k) := by
    have hp : IsProper (densityModularThreeGenericStructure k) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
        (densityModularThreeStructure_smooth_proper k).2
    infer_instance
  obtain ⟨a, ha, hstart, hisog, hp⟩ := theorem15_sporadic_on_compactifications
    densityModularThreeGeneric densityModularThreeGenericStructure densityModularThreeGenericOpen
    densityModularThreeGenericOpen_isOpenImmersion hFiniteType
    densityModularThreeGenericOpen_comp hDensity
  refine ⟨a, ha, hstart, hisog, fun k ↦ ?_⟩
  obtain ⟨y, f, hs, hd, hf, hj⟩ := hp k
  exact ⟨densityModularThreeGenericOpen k y, f, hs, hd,
    congrArg (fun z : rationalYOne (level k) ↦ densityModularThreeGenericOpen k z) hf, hj⟩

#print axioms theorem15_sporadic_on_canonicalThreeModels

end
end NajmanSupersingular.YOneModel
