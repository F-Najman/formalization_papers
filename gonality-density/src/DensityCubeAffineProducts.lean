module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sets.OpenCover

/-! # Affine boxes in a scheme pullback

Source port from AxiomMath/Stacks at c496df0d9beea9deaeabcea8492605f9a0a2313b.
The upstream source is licensed under Apache-2.0.
The ring-of-sections statement is used by the degree-one Čech argument for the cube theorem.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S} {p' : X' ⟶ S'} {g : S' ⟶ S}
  {V : S.Opens} {U : X.Opens} {V' : S'.Opens} {U' : X'.Opens}

/-- **In a cartesian square of schemes, the intersection of the preimages of two affine opens
over a common affine open of the base is affine.** It is the fibre product of the two over that
common open, and a fibre product of affine schemes is affine. -/
theorem IsAffineOpen.inf_preimage_of_cubePullback (H : IsPullback f p' p g)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ p ⁻¹ᵁ V)
    (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hU' : U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V') :
    IsAffineOpen U' := by
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : IsAffine V'.toScheme := hV'
  exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE H hV'V hUV hU')

/-- **In a cartesian square of schemes, the rings of sections over a product of affine opens
form a pushout square.** For `V` affine in `S`, `U ≤ p ⁻¹ᵁ V` affine in `X`, `V' ≤ g ⁻¹ᵁ V`
affine in `S'` and `U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V'`, the square

```
Γ(S, V)  ⟶ Γ(X, U)
   |          |
   v          v
Γ(S', V') ⟶ Γ(X', U')
```

of maps on sections is a pushout square of commutative rings. -/
theorem isPushout_appLE_of_cubePullback (H : IsPullback f p' p g)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ p ⁻¹ᵁ V)
    (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hU' : U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V') :
    IsPushout (p.appLE V U hUV) (g.appLE V V' hV'V)
      (f.appLE U U' (hU'.le.trans inf_le_left)) (p'.appLE V' U' (hU'.le.trans inf_le_right)) := by
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : IsAffine V'.toScheme := hV'
  refine (isPushout_appTop_of_isPullback
    (Scheme.Hom.isPullback_resLE H hV'V hUV hU')).of_iso V.topIso U.topIso V'.topIso U'.topIso
      ?_ ?_ ?_ ?_ <;>
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]


end AlgebraicGeometry

#print axioms AlgebraicGeometry.isPushout_appLE_of_cubePullback

end
