import Paper63Standalone71Action

/-! The proper deck actions induce the prescribed affine generator action on rational functions. -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaFunctionFieldQuotient

namespace Paper63IgusaDeckTransport
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

universe u

section Transport

variable {K : Type u} [Field K] {X Y U V : Scheme.{u}}
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
  [X.IsCurveOver K] [IsRegular X] [IsIntegral Y] [IsIntegral U] [IsIntegral V]
  [IsSeparated (Y ↘ Spec (.of K))]
  (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of K))]
  (g : U ⟶ V) [IsDominant g] [g.IsOver (Spec (.of K))]
  (e : X.functionField ≃ₐ[K] U.functionField)
  (b : Y.functionField →+* V.functionField)
  (he : ∀ z, e (f.functionFieldMap.hom z) = g.functionFieldMap.hom (b z))

private def groundFieldDeck (a : Aut (Over.mk g)) : U.functionField ≃ₐ[K] U.functionField :=
  AlgEquiv.ofRingEquiv (f := (deckOnField g a).toRingEquiv) (fun c ↦ by
    let x := algebraMap K V.functionField c
    have h := (g.functionFieldMap_algebraMap K c).symm
    rw [h]
    exact (deckOnField g a).commutes
      (⟨g.functionFieldMap.hom x, RingHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ : baseField g))

private def transportedFieldDeck (a : Aut (Over.mk g)) :
    X.functionField ≃ₐ[K] X.functionField :=
  (e.trans (groundFieldDeck g a)).trans e.symm

omit [IsRegular X] in
private theorem transportedFieldDeck_apply (a : Aut (Over.mk g)) (z : X.functionField) :
    e (transportedFieldDeck g e a z) = deckOnField g a (e z) :=
  e.apply_symm_apply _

include he in
omit [IsRegular X] [Y.Over (Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))] [f.IsOver (Spec (.of K))] in
private theorem transportedFieldDeck_fixes (a : Aut (Over.mk g)) (z : Y.functionField) :
    transportedFieldDeck g e a (f.functionFieldMap.hom z) = f.functionFieldMap.hom z := by
  apply e.injective
  rw [transportedFieldDeck_apply, he]
  exact (deckOnField g a).commutes
    (⟨g.functionFieldMap.hom (b z), RingHom.mem_fieldRange.mpr ⟨b z, rfl⟩⟩ : baseField g)

private def transportedSchemeIso (a : Aut (Over.mk g)) : X ≅ X :=
  Scheme.isoOfFunctionFieldAlgEquiv (Scheme.IsCurveOver.valuationRing_stalk K X)
    (Scheme.IsCurveOver.valuationRing_stalk K X) (transportedFieldDeck g e a)

private theorem transportedSchemeIso_pullback (a : Aut (Over.mk g)) (z : X.functionField) :
    (transportedSchemeIso g e a).hom.functionFieldMap.hom z = transportedFieldDeck g e a z := by
  let φ := transportedFieldDeck g e a
  let hX := Scheme.IsCurveOver.valuationRing_stalk K X
  change (Scheme.homOfFunctionFieldAlgHom hX φ.toAlgHom).functionFieldMap.hom z = φ z
  exact congrArg (fun m ↦ m.hom z) (Scheme.functionFieldMap_homOfFunctionFieldAlgHom hX φ.toAlgHom)

private def transportDeck (a : Aut (Over.mk g)) : Aut (Over.mk f) := by
  let d := transportedSchemeIso g e a
  have hd : d.hom.IsOver (Spec (.of K)) := by dsimp [d, transportedSchemeIso]; infer_instance
  have hf : d.hom ≫ f = f := by
    apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of K))
    rw [Scheme.Hom.functionFieldMap_comp]
    exact CommRingCat.hom_ext (RingHom.ext fun z ↦
      (transportedSchemeIso_pullback g e a (f.functionFieldMap.hom z)).trans
        (transportedFieldDeck_fixes f g e b he a z))
  have hi : d.inv ≫ f = f :=
    (congrArg (d.inv ≫ ·) hf).symm.trans (d.inv_hom_id_assoc f)
  exact Aut.of (Over.isoMk d.symm hi)

private theorem transportDeck_onField (a : Aut (Over.mk g)) (z : X.functionField) :
    e (deckOnField f (transportDeck f g e b he a) z) = deckOnField g a (e z) := by
  change e ((transportedSchemeIso g e a).hom.functionFieldMap.hom z) = _
  rw [transportedSchemeIso_pullback, transportedFieldDeck_apply]

variable [IsSeparated f]

def transportDeckHom : Aut (Over.mk g) →* Aut (Over.mk f) where
  toFun := transportDeck f g e b he
  map_one' := by
    apply deckOnField_injective f
    ext z
    apply e.injective
    simp only [transportDeck_onField, map_one, AlgEquiv.one_apply]
  map_mul' a c := by
    apply deckOnField_injective f
    ext z
    apply e.injective
    simp only [map_mul, AlgEquiv.mul_apply, transportDeck_onField]

/-- Conjugation by the proper-to-affine field isomorphism recovers the affine inverse pullback. -/
theorem transportDeckHom_onField (a : Aut (Over.mk g)) (z : X.functionField) :
    e (deckOnField f (transportDeckHom f g e b he a) z) = deckOnField g a (e z) :=
  transportDeck_onField f g e b he a z

/-- Equality of transported deck transformations detects equality on the affine cover. -/
theorem transportDeckHom_injective [IsSeparated g] :
    Function.Injective (transportDeckHom f g e b he) := by
  intro a c h
  apply deckOnField_injective g
  apply AlgEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  change transportDeck f g e b he a = transportDeck f g e b he c at h
  rw [← transportDeck_onField f g e b he a, ← transportDeck_onField f g e b he c, h]

end Transport
end
end Paper63IgusaDeckTransport
