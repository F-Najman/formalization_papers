import DensityMordellLangWeightedPolarization

/-!
# Quadratic exponents for the weighted difference line

The cube relation expresses the actual pullback in fixed line-bundle
directions. The exponents are the square weights and the adjacent
products of weights.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

set_option backward.isDefEq.respectTransparency false in
/-- The weighted difference pullback is a product in fixed Picard
directions, with exponents quadratic in the weights. -/
theorem weightedDifference_pullback_eq_quadratic_product {X : Fin (n + 1) → Over B}
    (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ) (L : LineBundleClass J.toScheme)
    (hSym : LineBundleClass.pullback (ι[G]).left L = L) (hCube : CubicalLineBundleClass J L) :
    let f (i : Fin (n + 1)) := Pi.π X i ≫ e i
    let c := abelianPullbackClass J L (∏ᶜ X)
    LineBundleClass.pullback (weightedAbelianDifference e w).left (differenceTargetClass (n := n) L) =
      ∏ i : Fin n, (LineBundleClass.pullback (f i.succ).left L ^ (w i.succ ^ 2) *
        LineBundleClass.pullback (f i.castSucc).left L ^ (w i.castSucc ^ 2)) /
          ((cubicalCross c (Additive.ofMul (f i.succ)) (Additive.ofMul (f i.castSucc))).toMul ^
            (w i.succ * w i.castSucc)) := by
  let β := weightedAbelianDifference e w
  let f (i : Fin (n + 1)) := Pi.π X i ≫ e i
  let c := abelianPullbackClass J L (∏ᶜ X)
  let Z := ∏ᶜ (fun _ : Fin n => G)
  let p (i : Fin n) : Z ⟶ G := Pi.π (fun _ : Fin n => G) i
  change (LineBundleClass.pullbackHom β.left) (∏ i, LineBundleClass.pullback (p i).left L) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  have hi : β ≫ p i = (f i.succ) ^ w i.succ / (f i.castSucc) ^ w i.castSucc := by
    simp only [β, p, f, weightedAbelianDifference, variedAbelianDifference, Pi.lift_comp_π,
      MonObj.comp_pow, Category.comp_id]
  rw [show β.left ≫ (p i).left = (β ≫ p i).left from rfl, hi]
  exact abelianPullbackClass_weighted_difference J L hSym hCube (∏ᶜ X) (w i.succ) (w i.castSucc)
    (Additive.ofMul (f i.succ)) (Additive.ofMul (f i.castSucc))

end
end GonalityDensity

#print axioms GonalityDensity.weightedDifference_pullback_eq_quadratic_product
