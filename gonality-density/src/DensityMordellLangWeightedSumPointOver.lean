import DensityMordellLangWeightedPolarization
import DensityMordellLangDyadicFrameTensorEvaluation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace GonalityDensity
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {J : AbelianVariety k}
local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

set_option backward.isDefEq.respectTransparency false in
/-- Composing the geometric adjacent-sum morphism with an extension point
gives the adjacent sums of the actual factor points. -/
theorem pointOver_comp_weightedAbelianSum_projection
    {n : ℕ} {X : Fin (n+1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n+1) → ℕ)
    (q : Over.mk (Spec.algebraMap k L) ⟶ ∏ᶜ X) (i : Fin n) :
    let a (j : Fin (n+1)) : Additive (Over.mk (Spec.algebraMap k L) ⟶ G) :=
      Additive.ofMul (q ≫ Pi.π X j ≫ e j)
    q ≫ weightedAbelianSum e w ≫ Pi.π (fun _ : Fin n => G) i =
      ((w i.succ) • a i.succ + (w i.castSucc) • a i.castSucc).toMul := by
  dsimp only
  rw [weightedAbelianSum, Pi.lift_comp_π, MonObj.comp_mul]
  change (q ≫ (Pi.π X i.succ ≫ e i.succ) ^ w i.succ) *
    (q ≫ (Pi.π X i.castSucc ≫ e i.castSucc) ^ w i.castSucc) = _
  rw [MonObj.comp_pow, MonObj.comp_pow]
  rfl

end GonalityDensity

#print axioms GonalityDensity.pointOver_comp_weightedAbelianSum_projection
