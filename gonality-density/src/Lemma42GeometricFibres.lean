import Lemma42MarkedFamily

/-! # The unique effective divisor over each geometric point in Lemma 4.2 -/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Lemma42

noncomputable section

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k))
  [IsProper p] [RelativeDimensionLE 1 p] [HasPicardScheme p]
  {B : Over (Spec (.of k))} {d : ℕ} (b : B ⟶ picardScheme p)

set_option backward.isDefEq.respectTransparency false in
/-- A single degree-d divisor over the residue field works for all geometric
points, simultaneously. The uniqueness quantifier ranges over all relative
effective Cartier divisors of that degree over the geometric point. -/
theorem geometric_fibres_of_divisor_family (h : HasDivisorFamily p d b) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.obj (op B),
      let v := D.val.val.subschemeι ≫ pullback.fst B.hom p
      IsFinite v ∧ Flat v ∧ (∀ t, v.finrank t = d) ∧
      ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
        (y : Over.mk (Spec.algebraMap k Ω) ⟶ B),
        let r := (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map y.op D
        effectiveDivisorPicardClass p r = (picardSchemeRepresentableBy p).homEquiv (y ≫ b) ∧
        ∃! E : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.obj
            (op (Over.mk (Spec.algebraMap k Ω))),
          effectiveDivisorPicardClass p E = (picardSchemeRepresentableBy p).homEquiv (y ≫ b) := by
  obtain ⟨D, hfin, hflat, hdeg, _, hu⟩ := h
  refine ⟨D, hfin, hflat, hdeg, ?_⟩
  intro Ω _ _ _ y
  let r := (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map y.op D
  have hr := (hu y r).mp rfl
  exact ⟨hr, ⟨r, hr, fun t ht ↦ (hu y t).mpr ht⟩⟩

end
end Lemma42

#print axioms Lemma42.geometric_fibres_of_divisor_family
