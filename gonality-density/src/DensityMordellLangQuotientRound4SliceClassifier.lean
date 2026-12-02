import DensityMordellLangQuotientRound4AffineQuotient
import DensityMordellLangQuotientRound4IntegralSlice
import DensityMordellLangQuotientRound4RelationOver
import DensityMordellLangQuotientRound4Saturation

/-!
# An affine representative for the same-coset relation on a slice
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => Spec (CommRingCat.of k)

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- An integral affine transverse slice has a nonempty affine open on
which subgroup cosets have a finite faithfully flat affine classifier. -/
theorem exists_affine_cosetSliceClassifier {J C : AbelianVariety k} {T : Over B}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] (t : T ⟶ J.toOver)
    [IsAffine T.left] [IsIntegral T.left] [Etale (cosetSliceAction i t).left] :
    ∃ (T' Q : Over B) (j : T' ⟶ T) (q : T' ⟶ Q),
      Nonempty T'.left ∧ IsOpenImmersion j.left ∧ IsAffine T'.left ∧ IsAffine Q.left ∧
      IsFinite q.left ∧ Flat q.left ∧ Surjective q.left ∧ LocallyOfFinitePresentation q.left ∧
      ∀ {X : Over B} (a b : X ⟶ T'), a ≫ q = b ≫ q ↔
        ∃ c : X ⟶ C.toOver, a ≫ j ≫ t = (c ≫ i) * (b ≫ j ≫ t) := by
  let P := cosetSliceRelation i t
  let p₁ := cosetSliceFst i t
  let p₂ := cosetSliceSnd i t
  have : Mono i := Over.mono_of_mono_left i
  have hEq : IsEquivalenceRelation p₁.left p₂.left :=
    isEquivalenceRelation_over_left p₁ p₂ (isEquivalenceRelation_cosetSlice i t)
  obtain ⟨hAff, hEt₁, hEt₂⟩ := cosetSliceRelation_affine_etale i t
  have : IsAffine P.left := hAff
  have : Etale p₁.left := hEt₁
  have : Etale p₂.left := hEt₂
  have hChar : CharZero Γ(T.left, ⊤) := by
    let f := T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    let := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  obtain ⟨V, hV, hVa, _, Q, q, hQa, hQf, hQflat, hQsurj, hQft, hQ⟩ :=
    exists_affine_quotient_on_stable_open p₁.left p₂.left
  let baseMap := V.ι ≫ T.hom
  have hBase {X : Scheme.{u}} (a b : X ⟶ V.toScheme) (h : a ≫ q = b ≫ q) :
      a ≫ baseMap = b ≫ baseMap := by
    obtain ⟨r, ha, hb⟩ := (hQ X a b).mp h
    change (a ≫ V.ι) ≫ T.hom = (b ≫ V.ι) ≫ T.hom
    rw [← ha, ← hb, Category.assoc, Category.assoc, p₁.w, p₂.w]
  let hDesc {Z : Scheme.{u}} (a b : Z ⟶ V.toScheme) (h : a ≫ q = b ≫ q) := hBase a b h
  let QtoBase := EffectiveEpi.desc q baseMap hDesc
  let T' := Over.mk baseMap
  let Q' := Over.mk QtoBase
  let j : T' ⟶ T := Over.homMk V.ι rfl
  let q' : T' ⟶ Q' := Over.homMk q (EffectiveEpi.fac q baseMap hDesc)
  refine ⟨T', Q', j, q', ⟨⟨genericPoint T.left, hV⟩⟩, inferInstanceAs (IsOpenImmersion V.ι),
    hVa, hQa, hQf, hQflat, hQsurj, hQft, fun {X} a b ↦ ?_⟩
  have hQ' : a ≫ q' = b ≫ q' ↔
      Rel.ofPairHom p₁ p₂ X (b ≫ j) (a ≫ j) := by
    rw [over_rel_ofPairHom_iff_left]
    change a ≫ q' = b ≫ q' ↔ Rel.ofPairHom p₁.left p₂.left X.left
      (b.left ≫ V.ι) (a.left ≫ V.ι)
    rw [← hQ X.left b.left a.left, eq_comm]
    exact ⟨congrArg Over.Hom.left, fun h ↦ by apply Over.OverMorphism.ext; exact h⟩
  rw [hQ', cosetSliceRelation_iff i t]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hh := congrArg (fun z : X ⟶ J.toOver ↦ z * ((b ≫ j) ≫ t)) hc
    simpa only [Category.assoc, div_mul_cancel] using hh
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [Category.assoc, Category.assoc, hc, mul_div_cancel_right]

#print axioms exists_affine_cosetSliceClassifier

end
end GonalityDensity
