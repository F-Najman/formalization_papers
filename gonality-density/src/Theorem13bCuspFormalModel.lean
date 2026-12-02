import Theorem13bCuspArithmeticCharts
import Theorem13bCuspAffineRestriction
import Theorem13bCuspFormalJ

/-! The puncture of the actual arithmetic full-level formal Tate chart. -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry Polynomial SectionFive.GoodPrime
open NajmanSupersingular.YOneModel
open scoped PowerSeries TensorProduct

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hg : ¬ p ∣ N) (hl : 4 ≤ N)
variable (C : Type) [CommRing C] [Algebra (DVR p) C] [Algebra (PrimeToLevelRing N) C]

local notation "R" => DVR p
local notation "A" => C⟦X⟧
local notation "D" => PuncturedTateDisk C
local notation "F" => fullProjectiveJ N p hg hl
local notation "j" => arithmeticTateFormalJ p C

private abbrev TatePuncture : Spec (.of D) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A D))

/-- The actual full-level arithmetic compactification pulled back to the formal Tate disk. -/
abbrev arithmeticFullTateFormal := pullback (F).fromNormalization j

/-- The formal disk structure map of the actual arithmetic model. -/
abbrev arithmeticFullTateFormalStructure :
    arithmeticFullTateFormal N p hg hl C ⟶ Spec (.of A) := pullback.snd _ _

omit [Algebra (PrimeToLevelRing N) C] in
theorem arithmeticFullTateFormalStructure_finite :
    IsFinite (arithmeticFullTateFormalStructure N p hg hl C) := by
  have := compactFull_finite N p hg hl
  infer_instance

/-- The puncture of the formal arithmetic compactification is its actual affine j-cover on
the punctured Tate disk, with the comparison over that disk. -/
theorem arithmeticFullTateFormalPuncture_iso
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    ∃ e : arithmeticFullTatePuncture N p hg hl C ≅
      pullback (arithmeticFullTateFormalStructure N p hg hl C) (TatePuncture C),
      e.hom ≫ pullback.snd _ _ = arithmeticFullTatePunctureToDisk N p hg hl C := by
  let f := (F).fromNormalization
  let t := arithmeticFullTateFormalStructure N p hg hl C
  let r := TatePuncture C
  let i := projectiveLine.polynomialChartι R 0
  let a := arithmeticTateAffineJ p C
  let b := TheoremTwelve.ArithmeticFull.goodPrimeAffineJ N p hg hl
  have h₁ := (IsPullback.of_hasPullback b a).paste_horiz (compactFull_affineJ_pullback N p hg hl)
  have h₂ := (IsPullback.of_hasPullback t r).paste_horiz (IsPullback.of_hasPullback f j)
  change IsPullback _ _ f (a ≫ i) at h₁
  have hcomp : a ≫ i = r ≫ j := arithmeticTateAffineJ_comp_chart p C N hg ht
  rw [hcomp] at h₁
  let e := h₁.isoPullback ≪≫ h₂.isoPullback.symm
  refine ⟨e, ?_⟩
  change (h₁.isoPullback.hom ≫ h₂.isoPullback.inv) ≫ pullback.snd t r = pullback.snd b a
  rw [Category.assoc, h₂.isoPullback_inv_snd, h₁.isoPullback_hom_snd]

/-- The global sections of the finite arithmetic full-level formal chart. -/
abbrev ArithmeticFullTateFormalRing := Γ(arithmeticFullTateFormal N p hg hl C, ⊤)

local notation "Full" => arithmeticFullTateFormal N p hg hl C
local notation "B" => ArithmeticFullTateFormalRing N p hg hl C
local notation "p₀" => arithmeticFullTateFormalStructure N p hg hl C
local notation "M" => arithmeticFullTatePuncture N p hg hl C
local notation "m" => arithmeticFullTatePunctureToDisk N p hg hl C
local notation "S" => Γ(M, ⊤)

abbrev arithmeticFullTateFormalBaseAlgebra : Algebra A B :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (p₀).appTop).hom.toAlgebra

attribute [local instance] arithmeticFullTateFormalBaseAlgebra

/-- The arithmetic Tate parameter on the full formal chart. -/
def arithmeticFullTateFormalParameter : B := algebraMap A B PowerSeries.X

local notation "q" => arithmeticFullTateFormalParameter N p hg hl C
local notation "Q" => Localization.Away q

private theorem arithmeticFullTateFormalParameter_algebraMap_X : algebraMap A B PowerSeries.X = q := rfl

abbrev arithmeticFullTateFormalPunctureAlgebra : Algebra A Q :=
  ((algebraMap B Q).comp (algebraMap A B)).toAlgebra

attribute [local instance] arithmeticFullTateFormalPunctureAlgebra

local instance : Algebra A S := tateSectionsPowerSeriesAlgebra C m
local instance : Algebra D S := tateSectionsAlgebra C m
local instance : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq' rfl

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic formal Tate model's localization at q is the arithmetic
full-level j-cover on the punctured Tate disk. -/
theorem arithmeticFullTateFormalRing_localization_algEquiv
    (ht : algebraMap (PrimeToLevelRing N) C = (algebraMap (DVR p) C).comp (coefficientMap p N hg)) :
    Nonempty (Q ≃ₐ[A] S) := by
  let r := TatePuncture C
  have : IsFinite p₀ := arithmeticFullTateFormalStructure_finite N p hg hl C
  have : IsAffine Full := isAffine_of_isAffineHom p₀
  have hp : p₀ = (Full).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    have halg : CommRingCat.ofHom (algebraMap A B) =
        (Scheme.ΓSpecIso (.of A)).inv ≫ (p₀).appTop := rfl
    rw [Scheme.isoSpec_hom, halg, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  obtain ⟨e₀, he₀⟩ := arithmeticFullTateFormalPuncture_iso N p hg hl C ht
  obtain ⟨e₁, _, he₁⟩ := Scheme.Hom.exists_pullback_isoSpec_tensorProduct p₀ r
    (.of A) (.of D) (.of B) (Iso.refl _) (Full).isoSpec (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hp)
    (by change r ≫ 𝟙 _ = 𝟙 _ ≫ r; simp)
  let T := D ⊗[A] B
  let e : M ≅ Spec (.of T) := e₀ ≪≫ e₁
  have hE : e.inv ≫ m =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : D →+* T)) := by
    change e₁.inv ≫ e₀.inv ≫ m = _
    rw [← he₀, Iso.inv_hom_id_assoc]
    simpa only [Iso.refl_inv, Category.comp_id] using he₁
  let h := (Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso (.of T)).commRingCatIsoToRingEquiv
  let hD : S ≃ₐ[D] T :=
    { h with
      commutes' x := by
        change ((Scheme.ΓSpecIso (.of T)).hom) (e.inv.appTop ((algebraMap D S) x)) = _
        have hEq : (m).appTop ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom =
            (Scheme.ΓSpecIso (.of D)).hom ≫
              CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : D →+* T) := by
          rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hE, Scheme.ΓSpecIso_naturality]
        change (((m).appTop ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom)
          ((Scheme.ΓSpecIso (.of D)).inv x)) = _
        rw [hEq, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
        rfl }
  let h' : S ≃ₐ[A] T := hD.restrictScalars A
  let _ : Algebra B T := Algebra.TensorProduct.rightAlgebra
  have htLoc : IsLocalization.Away (algebraMap A B PowerSeries.X) T :=
    IsLocalization.Away.tensorRight (PowerSeries.X : A) D
  rw [arithmeticFullTateFormalParameter_algebraMap_X] at htLoc
  let eT : T ≃ₐ[B] Q := IsLocalization.algEquiv (Submonoid.powers q) _ _
  let eTA : T ≃ₐ[A] Q :=
    { eT.toRingEquiv with
      commutes' x := by
        rw [IsScalarTower.algebraMap_apply A B T]
        exact eT.commutes (algebraMap A B x) }
  exact ⟨(h'.trans eTA).symm⟩

#print axioms arithmeticFullTateFormalPuncture_iso
#print axioms arithmeticFullTateFormalRing_localization_algEquiv

end
end Theorem13
