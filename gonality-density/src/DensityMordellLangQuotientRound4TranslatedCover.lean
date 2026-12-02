import DensityMordellLangQuotientRound4TranslationBaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Translates of a nonempty open over an algebraically closed field
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

local notation "B" => Spec (CommRingCat.of k)
local notation "E" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
/-- Every closed point of a scheme locally of finite type over an algebraically
closed field is the image of a rational section. -/
theorem exists_rational_section_of_isClosed {X : Scheme.{u}} (f : X ⟶ B)
    [LocallyOfFiniteType f] (x : X) (hx : IsClosed {x}) :
    ∃ s : B ⟶ X, s ≫ f = 𝟙 B ∧ ∀ z : ↥B, s z = x := by
  have : IsClosedImmersion (X.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hFin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
  have hφFin : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (hφ.symm ▸ hFin)
  let := φ.hom.toAlgebra
  have : Module.Finite k (X.residueField x) := hφFin
  let e := RingEquiv.ofBijective φ.hom (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  let s := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ X.fromSpecResidueField x
  refine ⟨s, ?_, fun z ↦ X.fromSpecResidueField_apply x _⟩
  rw [show s ≫ f = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (X.fromSpecResidueField x ≫ f)
    from Category.assoc _ _ _, ← hφ, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact e.symm_apply_apply a

set_option backward.isDefEq.respectTransparency false in
/-- The rational translates of any nonempty open of an abelian variety over
an algebraically closed field cover the ambient variety. -/
theorem exists_translate_open_range_cover {J : AbelianVariety k} {U : Over B}
    (u : U ⟶ J.toOver) [IsOpenImmersion u.left] [Nonempty U.left] (x : J.toScheme) :
    ∃ c : E ⟶ J.toOver, x ∈ Set.range (u ≫ (leftTranslation c).hom).left := by
  have : JacobsonSpace J.toScheme := LocallyOfFiniteType.jacobsonSpace J.toOver.hom
  obtain ⟨x₀, hx₀, hx₀Closed⟩ := nonempty_inter_closedPoints
    (Set.range_nonempty (f := u.left)) u.left.isOpenEmbedding.isOpen_range.isLocallyClosed
  obtain ⟨s₀, h₀, hx₀Eq⟩ := exists_rational_section_of_isClosed J.toOver.hom x₀ hx₀Closed
  let o : E ⟶ J.toOver := Over.homMk s₀ h₀
  let W (c : E ⟶ J.toOver) : J.toScheme.Opens :=
    ⟨Set.range (u ≫ (leftTranslation c).hom).left, by
      have : IsIso (leftTranslation c).hom.left := by
        change IsIso ((Over.forget B).map (leftTranslation c).hom)
        infer_instance
      exact (u.left ≫ (leftTranslation c).hom.left).isOpenMap.isOpen_range⟩
  have hAll (y : J.toScheme) (hy : IsClosed {y}) : y ∈ ⨆ c, W c := by
    obtain ⟨s, hs, hPoint⟩ := exists_rational_section_of_isClosed J.toOver.hom y hy
    let v : E ⟶ J.toOver := Over.homMk s hs
    let c := v / o
    apply Opens.mem_iSup.mpr
    refine ⟨c, ?_⟩
    obtain ⟨b, hb⟩ := hx₀
    refine ⟨b, ?_⟩
    let z : ↥B := default
    have hEq : o ≫ (leftTranslation c).hom = v := by
      rw [comp_leftTranslation_hom, toUnit_unique (toUnit E) (𝟙 E), Category.id_comp]
      exact div_mul_cancel _ _
    have h := congrArg (fun f : E ⟶ J.toOver ↦ f.left z) hEq
    change (leftTranslation c).hom.left (u.left b) = y
    rw [hb, ← hx₀Eq z, ← hPoint z]
    exact h
  have hTop : (⨆ c, W c) = ⊤ := by
    apply top_unique
    intro y _
    by_contra hne
    have hClosed : IsClosed (↑(⨆ c, W c) : Set J.toScheme)ᶜ := (iSup fun c ↦ W c).isOpen.isClosed_compl
    obtain ⟨r, hr, hrc⟩ := nonempty_inter_closedPoints
      (show (↑(⨆ c, W c) : Set J.toScheme)ᶜ.Nonempty from ⟨y, hne⟩) hClosed.isLocallyClosed
    exact hr (hAll r hrc)
  exact Opens.mem_iSup.mp (hTop.symm ▸ (show x ∈ (⊤ : J.toScheme.Opens) from trivial))

#print axioms exists_rational_section_of_isClosed
#print axioms exists_translate_open_range_cover

end
end GonalityDensity
