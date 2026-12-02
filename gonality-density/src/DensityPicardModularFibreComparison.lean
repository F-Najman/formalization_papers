import DensityPicardModularWittFibres
import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback

/-!
# Picard comparison for the actual modular fibres

The Picard presheaves under the geometric and rational fibre
identifications use pullback of invertible sheaves. In particular the
base-changed Witt Picard scheme represents the Picard sheaf of the
geometric curve with Frobenius and diamond agreement.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme NajmanSupersingular.YOneModel

namespace GonalityDensity

noncomputable section

universe u

/-- Isomorphic curves over the same base have isomorphic Picard sheaves. -/
def relativePicardFppfSheafSourceIso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) :
    relativePicardFppfSheaf Y.hom ≅ relativePicardFppfSheaf X.hom where
  hom := relativePicardFppfSheafPullback e.hom
  inv := relativePicardFppfSheafPullback e.inv
  hom_inv_id := by
    rw [← relativePicardFppfSheafPullback_comp, e.inv_hom_id, relativePicardFppfSheafPullback_id]
  inv_hom_id := by
    rw [← relativePicardFppfSheafPullback_comp, e.hom_inv_id, relativePicardFppfSheafPullback_id]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "W" => geometricWittDVR 3
local notation "S" => Spec (CommRingCat.of (geometricWittDVR 3))

local notation "c" k => densityModularWittStructure k
local notation "a" => densityThreeWittSpecialBase
local notation "p" k => pullback.fst densityThreeWittSpecialBase (densityModularWittStructure k)
local notation "q" k => pullback.snd (densityModularThreeNineStructure k) ternaryBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- The Picard sheaves of the Witt geometric fibre and the curve used
for Frobenius agreement agree by actual pullback of invertible sheaves. -/
def densityModularWittSpecialPicardSheafIso (k : ℕ) :
    relativePicardFppfSheaf (q k) ≅ relativePicardFppfSheaf (p k) :=
  relativePicardFppfSheafSourceIso
    (X := Over.mk (p k)) (Y := Over.mk (q k))
    (Over.isoMk (densityModularWittSpecialIso k) (densityModularWittSpecialIso_comp k))

set_option backward.isDefEq.respectTransparency false in
/-- The special fibre of the actual Witt Picard scheme represents the
relative Picard functor of the curve carrying the geometric ninth-power
Frobenius and diamond comparison. -/
def densityModularWittSpecialPicardRepresentableBy (k : ℕ) :
    letI : HasPicardScheme (c k) := densityModularWitt_hasPicardScheme k
    ((relativePicardFppfSheaf (q k)).obj ⋙ forget AddCommGrpCat).RepresentableBy
      ((Over.pullback a).obj (picardScheme (c k))) := by
  let : HasPicardScheme (c k) := densityModularWitt_hasPicardScheme k
  let e := (sheafToPresheaf _ _).mapIso (densityModularWittSpecialPicardSheafIso k)
  exact (picardSchemeBaseChangeRepresentableBy (c k) a).ofIso
    (Functor.isoWhiskerRight e.symm (forget AddCommGrpCat))

set_option backward.isDefEq.respectTransparency false in
/-- The same canonical representative works over a characteristic-zero
Witt test field, viewed as a base change of the rational modular curve. -/
def densityModularWittGenericPicardRepresentableBy (k : ℕ)
    (K : Type) [Field K] [CharZero K] [Algebra W K] :
    letI : HasPicardScheme (c k) := densityModularWitt_hasPicardScheme k
    ((relativePicardFppfSheaf (pullback.fst (Spec.algebraMap ℚ K)
      (densityModularThreeGenericStructure k))).obj ⋙ forget AddCommGrpCat).RepresentableBy
      ((Over.pullback (Spec.algebraMap W K)).obj (picardScheme (c k))) := by
  let : HasPicardScheme (c k) := densityModularWitt_hasPicardScheme k
  let baseK := Spec.algebraMap W K
  let pK := pullback.fst baseK (c k)
  let qK := pullback.fst (Spec.algebraMap ℚ K) (densityModularThreeGenericStructure k)
  let i : Over.mk pK ≅ Over.mk qK :=
    Over.isoMk (densityModularWittGenericIso K k) (densityModularWittGenericIso_comp K k)
  let e := (sheafToPresheaf _ _).mapIso (relativePicardFppfSheafSourceIso i)
  exact (picardSchemeBaseChangeRepresentableBy (c k) baseK).ofIso
    (Functor.isoWhiskerRight e.symm (forget AddCommGrpCat))

#print axioms relativePicardFppfSheafSourceIso
#print axioms densityModularWittSpecialPicardSheafIso
#print axioms densityModularWittSpecialPicardRepresentableBy
#print axioms densityModularWittGenericPicardRepresentableBy

end
end GonalityDensity
