import DensityMordellLangQuotientRound4FibreStalkIdeal
import DensityMordellLangQuotientRound4FibreSquareAlgebra
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Étaleness from the closed-fibre map at a point
-/

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace GonalityDensity

noncomputable section

universe u

variable {X Y S Z : Scheme.{u}}

/-- The map on fibres of a morphism over a common base. -/
def closedFibreMap (f : X ⟶ Y) (p : Y ⟶ S) (e : Z ⟶ S) :
    pullback (f ≫ p) e ⟶ pullback p e :=
  pullback.lift (pullback.fst (f ≫ p) e ≫ f) (pullback.snd (f ≫ p) e)
    (by rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem closedFibreMap_fst (f : X ⟶ Y) (p : Y ⟶ S) (e : Z ⟶ S) :
    closedFibreMap f p e ≫ pullback.fst p e = pullback.fst (f ≫ p) e ≫ f := by
  simp [closedFibreMap]

@[reassoc (attr := simp)]
theorem closedFibreMap_snd (f : X ⟶ Y) (p : Y ⟶ S) (e : Z ⟶ S) :
    closedFibreMap f p e ≫ pullback.snd p e = pullback.snd (f ≫ p) e := by
  simp [closedFibreMap]

set_option backward.isDefEq.respectTransparency false in
private theorem ker_stalkMap_fibre_cast (p : Y ⟶ S) (e : Z ⟶ S) [IsClosedImmersion e]
    (hField : ∀ z : Z, IsField (Z.presheaf.stalk z))
    (x : ↥(pullback p e)) (y : Y) (hy : y = pullback.fst p e x) :
    RingHom.ker ((Y.presheaf.stalkCongr (.of_eq hy)).hom ≫ (pullback.fst p e).stalkMap x).hom =
      (maximalIdeal (S.presheaf.stalk (p y))).map (p.stalkMap y).hom := by
  subst y
  simpa [TopCat.Presheaf.stalkCongr_hom] using
    ker_stalkMap_fibre_of_closedImmersion_field_stalk p e hField x

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Suppose `X → Y → S` has flat composite and both `X` and `Y` are locally
Noetherian. An étale map of closed fibres gives étaleness near the underlying
point whenever the residual extension there is separable. -/
theorem exists_etale_of_etale_closedFibre
    (f : X ⟶ Y) (p : Y ⟶ S) (e : Z ⟶ S) [IsClosedImmersion e]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [LocallyOfFinitePresentation f] [Flat (f ≫ p)] [Etale (closedFibreMap f p e)]
    (hField : ∀ z : Z, IsField (Z.presheaf.stalk z)) (x' : ↥(pullback (f ≫ p) e))
    (hSep : let x := pullback.fst (f ≫ p) e x'
      letI := (f.stalkMap x).hom.toAlgebra
      letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
        inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
      Algebra.IsSeparable (ResidueField (Y.presheaf.stalk (f x)))
        (ResidueField (X.presheaf.stalk x))) :
    ∃ U : X.Opens, pullback.fst (f ≫ p) e x' ∈ U ∧ Etale (U.ι ≫ f) := by
  let X₀ := pullback (f ≫ p) e
  let Y₀ := pullback p e
  let b := pullback.fst (f ≫ p) e
  let a := pullback.fst p e
  let g := closedFibreMap f p e
  let x := b x'
  let y := f x
  let y' := g x'
  have hSq : b ≫ f = g ≫ a := (closedFibreMap_fst f p e).symm
  have hy : y = a y' := congrArg (fun k : X₀ ⟶ Y ↦ k x') hSq
  let Q := (Y.presheaf.stalkCongr (.of_eq hy)).hom
  let qA := Q ≫ a.stalkMap y'
  let qB := b.stalkMap x'
  let A := Y.presheaf.stalk y
  let B := X.presheaf.stalk x
  let R := S.presheaf.stalk (p y)
  let rA : R ⟶ A := p.stalkMap y
  let rB : R ⟶ B := (f ≫ p).stalkMap x
  let φ : A ⟶ B := f.stalkMap x
  have hTower : rA ≫ φ = rB := (Scheme.Hom.stalkMap_comp f p x).symm
  let := rA.hom.toAlgebra
  let := rB.hom.toAlgebra
  let := φ.hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hTower).symm
  have : IsLocalHom (algebraMap R A) := inferInstanceAs (IsLocalHom (p.stalkMap y).hom)
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat R B := Flat.stalkMap (f ≫ p) x
  have : Algebra.EssFiniteType A B := LocallyOfFiniteType.stalkMap f x
  have : Algebra.IsSeparable (ResidueField A) (ResidueField B) := hSep
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk y))
  have : IsNoetherianRing B := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have ha : Function.Surjective qA.hom := by
    exact (a.stalkMap_surjective y').comp (ConcreteCategory.bijective_of_isIso Q).surjective
  have hb : Function.Surjective qB.hom := b.stalkMap_surjective x'
  have hAk := ker_stalkMap_fibre_cast p e hField y' y hy
  have hBk := ker_stalkMap_fibre_of_closedImmersion_field_stalk (f ≫ p) e hField x'
  have hc : φ ≫ qB = qA ≫ g.stalkMap x' := by
    simpa only [Scheme.Hom.stalkMap_comp, Category.assoc, qA, qB, φ, Q, x, y'] using
      (Scheme.Hom.stalkMap_congr_hom (b ≫ f) (g ≫ a) hSq x')
  have hComm : (g.stalkMap x').hom.comp qA.hom = qB.hom.comp (algebraMap A B) :=
    (congrArg CommRingCat.Hom.hom hc).symm
  have hGflat : (g.stalkMap x').hom.Flat := Flat.stalkMap g x'
  have hGunr : (g.stalkMap x').hom.FormallyUnramified := FormallyUnramified.stalkMap g x'
  have hEt := flat_formallyUnramified_of_closedFibreSquare (R := R)
    qA.hom qB.hom (g.stalkMap x').hom ha hb hAk hBk hComm hGflat hGunr
  exact (Scheme.Hom.etaleAt_iff_stalkMap f x).mpr hEt

set_option backward.isDefEq.respectTransparency false in
/-- A rational section has trivial residual extension under any map over its base. -/
theorem isSeparable_stalkResidue_of_section (f : X ⟶ Y) (p : Y ⟶ S) (s : S ⟶ X)
    (hs : s ≫ f ≫ p = 𝟙 S) (z : S) :
    letI := (f.stalkMap (s z)).hom.toAlgebra
    letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f (s z))) (X.presheaf.stalk (s z))) :=
      inferInstanceAs (IsLocalHom (f.stalkMap (s z)).hom)
    Algebra.IsSeparable (ResidueField (Y.presheaf.stalk (f (s z))))
      (ResidueField (X.presheaf.stalk (s z))) := by
  let := (f.stalkMap (s z)).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f (s z))) (X.presheaf.stalk (s z))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (s z)).hom)
  have hcomp := TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section hs z
  rw [Scheme.residueFieldMap_comp] at hcomp
  have hpre := TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section
    (show (s ≫ f) ≫ p = 𝟙 S by rw [Category.assoc, hs]) z
  have : IsIso (p.residueFieldMap (f (s z))) := hpre
  have : IsIso (f.residueFieldMap (s z)) := IsIso.of_isIso_comp_left (p.residueFieldMap (f (s z))) _
  have hSurj := (ConcreteCategory.bijective_of_isIso (f.residueFieldMap (s z))).2
  change Function.Surjective (algebraMap (ResidueField (Y.presheaf.stalk (f (s z))))
    (ResidueField (X.presheaf.stalk (s z)))) at hSurj
  constructor
  intro b
  obtain ⟨a, rfl⟩ := hSurj b
  exact isSeparable_algebraMap a

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian presentations of the two fibres certify that the canonical
closed-fibre map is étale. -/
theorem etale_closedFibreMap_of_pullbackPresentations (f : X ⟶ Y) (p : Y ⟶ S) (e : Z ⟶ S)
    {X₀ Y₀ : Scheme.{u}} {a : X₀ ⟶ X} {b : Y₀ ⟶ Y} {r : X₀ ⟶ Z} {s : Y₀ ⟶ Z}
    (ha : IsPullback a r (f ≫ p) e) (hb : IsPullback b s p e)
    (g : X₀ ⟶ Y₀) [Etale g] (hf : a ≫ f = g ≫ b) (hS : r = g ≫ s) :
    Etale (closedFibreMap f p e) := by
  have hEq : ha.isoPullback.hom ≫ closedFibreMap f p e = g ≫ hb.isoPullback.hom := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, closedFibreMap_fst, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_fst] using hf
    · simpa only [Category.assoc, closedFibreMap_snd, IsPullback.isoPullback_hom_snd] using hS
  apply (MorphismProperty.cancel_left_of_respectsIso @Etale ha.isoPullback.hom _).mp
  rw [hEq]
  infer_instance

#print axioms closedFibreMap_fst
#print axioms closedFibreMap_snd
#print axioms exists_etale_of_etale_closedFibre
#print axioms isSeparable_stalkResidue_of_section
#print axioms etale_closedFibreMap_of_pullbackPresentations

end
end GonalityDensity
