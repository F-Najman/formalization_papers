import Theorem12ArithmeticFullOpenComponents
import Theorem12ArithmeticFullStrictHensel
import DensityPicardHenselianLifting
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-! # Henselian sections on components of the arithmetic full-level curve -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
namespace TheoremTwelve.ArithmeticFull
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsAlgClosed (ResidueField R)]
local notation "sp" => Spec.algebraMap R (ResidueField R)
local notation "η" => Spec.algebraMap R (FractionRing R)

theorem section_of_component_meeting_special (x : X)
    [Nonempty (↑(pullback (totalStructure f x) sp : Scheme.{u}) : Type u)] :
    ∃ s : Spec (.of R) ⟶ totalComponent f x, s ≫ totalStructure f x = 𝟙 _ := by
  let g := totalStructure f x
  have : Smooth g := inferInstanceAs (Smooth (totalInclusion f x ≫ f))
  obtain ⟨v,hv,_⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (pullback.snd g sp) (Set.univ_nonempty)
  obtain ⟨s,hs,_⟩ := GonalityDensity.exists_lift_localClosedPoint_of_smooth (.of R) g (v ≫ pullback.fst g sp)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, hv, Category.id_comp]; rfl)
  exact ⟨s,hs⟩

/-- An arithmetic component meeting the special fibre has geometrically integral generic fibre. -/
theorem genericComponent_geometricallyIntegral (x : X)
    [Nonempty (↑(pullback (totalStructure f x) sp : Scheme.{u}) : Type u)] :
    GeometricallyIntegral (pullback.snd (totalStructure f x) η) := by
  let g := totalStructure f x
  have : Smooth g := inferInstanceAs (Smooth (totalInclusion f x ≫ f))
  obtain ⟨s,hs⟩ := section_of_component_meeting_special f x
  change s ≫ g = 𝟙 _ at hs
  let t : Spec (.of (FractionRing R)) ⟶ pullback g η := pullback.lift (η ≫ s) (𝟙 _) (by simp [hs])
  have : IsIntegral (pullback g η) := genericTotalComponent_integral f x
  exact Smooth.geometricallyIntegral_of_section (s := t) (pullback.lift_snd ..)

#print axioms genericComponent_geometricallyIntegral
end
end TheoremTwelve.ArithmeticFull
