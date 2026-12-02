import IgusaGeometricFibreConjugacy
import IgusaUniquePlace
import Mathlib.RingTheory.Unramified.Field
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-! # Descent of rational functions from geometric fibres of a finite étale cover -/
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped IntermediateField
namespace IgusaAuxiliaryDescent
noncomputable section
universe u

/-- A function in a finite separable extension comes from the ground field precisely
when all its geometric embeddings take the same value. -/
theorem mem_base_of_embeddings {F E : Type u} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (x : E)
    (h : ∀ φ : Field.Emb F E, φ x = algebraMap E (AlgebraicClosure E) x) :
    x ∈ Set.range (algebraMap F E) := by
  let A := F⟮x⟯
  let res (g : Field.Emb A E) : Field.Emb F E := g.restrictScalars F
  have hs : Function.Surjective res := by
    intro g
    let j := IsScalarTower.toAlgHom F E (AlgebraicClosure E)
    have H : g.comp A.val = j.comp A.val := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact h g
    let g' : Field.Emb A E := {
      toRingHom := g.toRingHom
      commutes' := fun t => DFunLike.congr_fun H t }
    exact ⟨g', AlgHom.ext fun _ => rfl⟩
  have hcard := Nat.card_le_card_of_surjective res hs
  change Field.finSepDegree F E ≤ Field.finSepDegree A E at hcard
  rw [Field.finSepDegree_eq_finrank_of_isSeparable] at hcard
  have H := hcard.trans (Field.finSepDegree_le_finrank A E)
  rw [← Module.finrank_mul_finrank F A E] at H
  have hp := Module.finrank_pos (R := A) (M := E)
  have he : Module.finrank F A = 1 := by
    have := Module.finrank_pos (R := F) (M := A)
    nlinarith
  exact IntermediateField.finrank_adjoin_simple_eq_one_iff.mp he

section Geometry
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsDominant f]

private theorem algebraic_inputs [Etale f] :
    let _ := f.functionFieldMap.hom.toAlgebra
    Algebra.IsSeparable Y.functionField X.functionField ∧ FiniteDimensional Y.functionField X.functionField := by
  let h := f.genericPoint_eq_of_isDominant
  have stalk (y : Y) (hy : f (genericPoint X) = y) :
      let φ := Y.presheaf.stalkSpecializes (specializes_of_eq hy) ≫ f.stalkMap (genericPoint X)
      let _ := φ.hom.toAlgebra
      Algebra.FormallyUnramified (Y.presheaf.stalk y) X.functionField ∧
        Algebra.EssFiniteType (Y.presheaf.stalk y) X.functionField := by
    subst y
    dsimp only
    rw [show Y.presheaf.stalkSpecializes (specializes_of_eq (rfl : f (genericPoint X) = _)) = 𝟙 _ from Y.presheaf.stalkSpecializes_refl _ , Category.id_comp]
    exact
      And.intro (f.formallyUnramified_stalkMap_toAlgebra (genericPoint X))
        (f.essFiniteType_stalkMap_toAlgebra (genericPoint X))
  let _ := f.functionFieldMap.hom.toAlgebra
  let hu : Algebra.FormallyUnramified Y.functionField X.functionField := (stalk _ h).1
  let he : Algebra.EssFiniteType Y.functionField X.functionField := (stalk _ h).2
  let hs : Algebra.IsSeparable Y.functionField X.functionField := Algebra.FormallyUnramified.isSeparable _ _
  exact ⟨hs, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

/-- For a function on the source, equality of its values under all automorphisms
relating the geometric generic lifts implies that it descends. -/
theorem mem_range_of_fibre_orbit [Etale f]
    {I : Type*} (e : I → (X ≅ X))
    (horbit : ∀ {L : Type u} [Field L] [IsAlgClosed L] (a b : Spec (.of L) ⟶ X),
      a ≫ f = b ≫ f → ∃ i, a ≫ (e i).hom = b)
    (x : X.functionField) (hx : ∀ i, (e i).hom.functionFieldMap x = x) :
    x ∈ Set.range f.functionFieldMap.hom := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let : FiniteDimensional Y.functionField X.functionField := (algebraic_inputs f).2
  let : Algebra.IsSeparable Y.functionField X.functionField := (algebraic_inputs f).1
  apply mem_base_of_embeddings (F := Y.functionField) x
  intro φ
  let L := AlgebraicClosure X.functionField
  let j := CommRingCat.ofHom (algebraMap X.functionField L)
  let r := CommRingCat.ofHom φ.toRingHom
  let c := X.fromSpecStalk (genericPoint X)
  have base : f.functionFieldMap ≫ j = f.functionFieldMap ≫ r := by
    ext z
    exact (φ.commutes z).symm
  have hab : (Spec.map j ≫ c) ≫ f = (Spec.map r ≫ c) ≫ f := by
    rw [Category.assoc, Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, base]
  obtain ⟨i,hi⟩ := horbit (Spec.map j ≫ c) (Spec.map r ≫ c) hab
  rw [Category.assoc, ← (e i).hom.SpecMap_functionFieldMap_fromSpecStalk,
      ← Spec.map_comp_assoc] at hi
  have hh := Spec.map_inj.mp ((cancel_mono c).mp hi)
  have H := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x
  exact H.symm.trans (congrArg (algebraMap X.functionField L) (hx i))
end Geometry
end
end IgusaAuxiliaryDescent
