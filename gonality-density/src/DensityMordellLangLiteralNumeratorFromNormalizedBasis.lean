import DensityMordellLangLiteralAuxiliaryNumerators
import DensityMordellLangAuxiliaryTupleBasis

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open Finset
open scoped BigOperators

namespace GonalityDensity

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- Removing the universe lifts from the column labels preserves the
exact sparse homogeneous numerator tuple and its coefficient normalization. -/
theorem exists_literalNumerator_from_normalizedBasis
    {I A : Type} {J₀ : Type u} [Fintype J₀] [DecidableEq I]
    (F M E : InvertibleSheaf Y) (iso : F.obj ⊗ M.obj ≅ E.obj)
    (f : I → Γ(M.obj, ⊤)) (v : A → Γ(E.obj, ⊤))
    (a : J₀ ↪ (ULift.{u} I × ULift.{u} A)) (z : J₀ → k)
    (s : Γ(F.obj, ⊤))
    (h : externalAuxiliaryNumeratorTuple (k := k) F M E iso
      (fun i : ULift.{u} I => f i.down) s =
        ∑ t : J₀, z t • (Pi.single (a t).1 (v (a t).2.down) : ULift.{u} I → Γ(E.obj, ⊤))) :
    ∃ b : J₀ ↪ I × A,
      (∀ t, b t = ((a t).1.down,(a t).2.down)) ∧
      externalAuxiliaryNumeratorTuple (k := k) F M E iso f s =
        fun i => ∑ t, if (b t).1 = i then z t • v (b t).2 else 0 := by
  classical
  let e : (ULift.{u} I × ULift.{u} A) ≃ I × A :=
    Equiv.prodCongr Equiv.ulift Equiv.ulift
  let b := a.trans e.toEmbedding
  refine ⟨b,fun _ => rfl,?_⟩
  funext i
  have hh := congrFun h (ULift.up i)
  change externalAuxiliaryNumeratorTuple (k := k) F M E iso f s i = _ at hh
  rw [hh, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  change z t • (Pi.single (a t).1 (v (a t).2.down) : ULift.{u} I → Γ(E.obj, ⊤)) (ULift.up i) =
    if (a t).1.down = i then z t • v (a t).2.down else 0
  by_cases he : (a t).1.down = i
  · have hh' : (a t).1 = ULift.up i := ULift.ext he
    rw [ite_eq_left he, hh', Pi.single_eq_same]
  · have hh' : ULift.up i ≠ (a t).1 := fun ht => he (congrArg ULift.down ht.symm)
    rw [ite_eq_right he, Pi.single_eq_of_ne hh', smul_zero]

end GonalityDensity

#print axioms GonalityDensity.exists_literalNumerator_from_normalizedBasis
