import DensityMordellLangConnectedKernel
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Scheme-theoretic images of abelian homomorphisms

Over a perfect field the actual scheme-theoretic image is a closed abelian
subvariety and the projection onto it is a surjective abelian homomorphism.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A scheme-morphism property stable under base change and composition is
preserved by products of morphisms over the base. -/
theorem morphismProperty_tensorHom_left {S : Scheme.{u}} {W X Y Z : Over S}
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (f : W ⟶ X) (g : Y ⟶ Z) (hf : P f.left) (hg : P g.left) :
    P (f ⊗ₘ g).left := by
  have hL : IsPullback (pullback.snd X.hom Y.hom) (X ◁ g).left
      g.left (pullback.snd X.hom Z.hom) := by
    have h : IsPullback (pullback.snd X.hom Y.hom) ((X ◁ g).left ≫ pullback.fst X.hom Z.hom)
        (g.left ≫ Z.hom) X.hom := by
      rw [Over.whiskerLeft_left_fst, Over.w]
      exact (IsPullback.of_hasPullback X.hom Y.hom).flip
    exact h.of_bot (Over.whiskerLeft_left_snd g).symm (IsPullback.of_hasPullback X.hom Z.hom).flip
  have hR : IsPullback (pullback.fst W.hom Y.hom) (f ▷ Y).left
      f.left (pullback.fst X.hom Y.hom) := by
    have h : IsPullback (pullback.fst W.hom Y.hom) ((f ▷ Y).left ≫ pullback.snd X.hom Y.hom)
        (f.left ≫ X.hom) Y.hom := by
      rw [Over.whiskerRight_left_snd, Over.w]
      exact IsPullback.of_hasPullback W.hom Y.hom
    exact h.of_bot (Over.whiskerRight_left_fst f).symm (IsPullback.of_hasPullback X.hom Y.hom)
  have hPL : P (X ◁ g).left := MorphismProperty.of_isPullback hL hg
  have hPR : P (f ▷ Y).left := MorphismProperty.of_isPullback hR hf
  rw [tensorHom_def, Over.comp_left]
  exact P.comp_mem _ _ hPR hPL

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
private theorem isProper_abelianHom_left {J A : AbelianVariety k} (f : J.toOver ⟶ A.toOver) :
    IsProper f.left := by
  have : IsProper (f.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp _ A.toOver.hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The actual closed scheme-theoretic image of a homomorphism of abelian
varieties carries the structure of a proper geometrically integral group. -/
theorem exists_grpObj_abelianHom_image [PerfectField k] {J A : AbelianVariety k}
    (f : J.toOver ⟶ A.toOver) [IsMonHom f] [IsProper f.left] :
    let P : Over B := Over.mk (f.left.imageι ≫ A.toOver.hom)
    let j : P ⟶ A.toOver := Over.homMk f.left.imageι
    let p : J.toOver ⟶ P := Over.homMk f.left.toImage (by
      change f.left.toImage ≫ (f.left.imageι ≫ A.toOver.hom) = J.toOver.hom
      rw [← Category.assoc, f.left.toImage_imageι, Over.w])
    ∃ G : GrpObj P, letI := G
      IsMonHom p ∧ IsMonHom j ∧ Surjective p.left ∧ IsProper P.hom ∧ GeometricallyIntegral P.hom := by
  let K := f.left.ker
  let P : Over B := Over.mk (f.left.imageι ≫ A.toOver.hom)
  let j : P ⟶ A.toOver := Over.homMk f.left.imageι
  let p : J.toOver ⟶ P := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ (f.left.imageι ≫ A.toOver.hom) = J.toOver.hom
    rw [← Category.assoc, f.left.toImage_imageι, Over.w])
  have hpj : p ≫ j = f := Over.OverMorphism.ext f.left.toImage_imageι
  have hJ : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion f.left.imageι)
  have hClosedRange : IsClosed (Set.range f.left) := by
    simpa only [Set.image_univ] using f.left.isClosedMap Set.univ isClosed_univ
  have hSurj : Surjective p.left := ⟨f.left.toImage_surjective_of_isClosed_range hClosedRange⟩
  have hProper : IsProper P.hom := by change IsProper (f.left.imageι ≫ A.toOver.hom); infer_instance
  have hRed : IsReduced P.left := inferInstanceAs (IsReduced f.left.image)
  have hUnitRed : IsReduced (𝟙_ (Over B)).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  have hRed2 : IsReduced (P ⊗ P).left := isReduced_pullback_of_perfectField P.hom P.hom
  have hImage : (K.support : Set A.toScheme) = Set.range f.left := by
    rw [Scheme.Hom.support_ker, hClosedRange.closure_eq]
  have hK : j.left.ker = Scheme.IdealSheafData.vanishingIdeal K.support := by
    change K.subschemeι.ker = _
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.vanishingIdeal_support,
      (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq K).mp hRed]
  have hTensor : Surjective (p ⊗ₘ p).left := morphismProperty_tensorHom_left (@Surjective) p p hSurj hSurj
  obtain ⟨G, hj⟩ : ∃ G : GrpObj P, letI := G; IsMonHom j := by
    apply (GroupScheme.exists_grpObj_isMonHom_iff_ker_le j).mpr
    rw [hK]
    refine ⟨?_, ?_, ?_⟩ <;> apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset <;>
      rw [hImage]
    · rw [← IsMonHom.one_hom f]
      rintro _ ⟨x, rfl⟩
      exact ⟨η[J.toOver].left x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := (p ⊗ₘ p).left.surjective x
      have hM : (p ⊗ₘ p) ≫ (j ⊗ₘ j) ≫ μ[A.toOver] = μ[J.toOver] ≫ f := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, hpj, IsMonHom.mul_hom]
      exact ⟨μ[J.toOver].left y, (congrArg (fun h : J.toOver ⊗ J.toOver ⟶ A.toOver ↦
        h.left y) hM).symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := p.left.surjective x
      have hV : p ≫ j ≫ ι[A.toOver] = ι[J.toOver] ≫ f := by
        rw [← Category.assoc, hpj, GrpObj.inv_hom]
      exact ⟨ι[J.toOver].left y, (congrArg (fun h : J.toOver ⟶ A.toOver ↦
        h.left y) hV).symm⟩
  let _ : GrpObj P := G
  have : Mono j := Over.mono_of_mono_left j
  have hp : IsMonHom p := by
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc, hpj, IsMonHom.one_hom f, IsMonHom.one_hom j]
    · apply (cancel_mono j).mp
      rw [Category.assoc, hpj, IsMonHom.mul_hom f, Category.assoc, IsMonHom.mul_hom j,
        ← Category.assoc, tensorHom_comp_tensorHom, hpj]
  have hGC : GeometricallyIrreducible (p.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have hGI : GeometricallyIrreducible P.hom :=
    GeometricallyIrreducible.of_comp_of_surjective p.left P.hom
  have hGR : GeometricallyReduced P.hom := geometricallyReduced_of_perfectField P.hom
  exact ⟨G, hp, hj, hSurj, hProper,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible P.hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of abelian varieties over a perfect field factors through
its abelian image by a surjective abelian homomorphism. -/
theorem exists_surjective_abelianImage_factorization [PerfectField k] {J A : AbelianVariety k}
    (f : J.toOver ⟶ A.toOver) [IsMonHom f] :
    ∃ (I : AbelianVariety k) (p : J.toOver ⟶ I.toOver) (j : I.toOver ⟶ A.toOver),
      IsMonHom p ∧ IsMonHom j ∧ Surjective p.left ∧ IsClosedImmersion j.left ∧ p ≫ j = f := by
  have hProper : IsProper f.left := isProper_abelianHom_left f
  obtain ⟨G, hp, hj, hSurj, hProperI, hGI⟩ := exists_grpObj_abelianHom_image f
  let P : Over B := Over.mk (f.left.imageι ≫ A.toOver.hom)
  let I : AbelianVariety k := ⟨P, G, hProperI, hGI⟩
  let j : I.toOver ⟶ A.toOver := Over.homMk f.left.imageι
  let p : J.toOver ⟶ I.toOver := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ (f.left.imageι ≫ A.toOver.hom) = J.toOver.hom
    rw [← Category.assoc, f.left.toImage_imageι, Over.w])
  exact ⟨I, p, j, hp, hj, hSurj, inferInstanceAs (IsClosedImmersion f.left.imageι),
    Over.OverMorphism.ext f.left.toImage_imageι⟩

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism to an ambient abelian variety yields the ordinary quotient
by the killed subvariety if its identity fibre is smooth, connected and has
the subvariety's dimension. Surjectivity onto the ambient target is not needed. -/
theorem exists_abelianQuotient_of_ambient_connectedKernel [PerfectField k]
    {J C A : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsClosedImmersion i.left]
    (f : J.toOver ⟶ A.toOver) [IsMonHom f] (hKill : i ≫ f = 1)
    [Smooth (pullback f η[A.toOver]).hom] [ConnectedSpace (pullback f η[A.toOver]).left]
    (hDim : topologicalKrullDim (pullback f η[A.toOver]).left ≤ C.dim) :
    ∃ (I : AbelianVariety k) (q : J.toOver ⟶ I.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[I.toOver] := by
  obtain ⟨I, q, j, hq, hj, hSurj, hClosed, hqj⟩ := exists_surjective_abelianImage_factorization f
  have : Mono j := Over.mono_of_mono_left j
  have hF := isPullback_of_smooth_connected_kernel_hom_dimension i f hKill hDim
  let U := 𝟙_ (Over B)
  have hOuter : IsPullback (toUnit C.toOver ≫ 𝟙 U) i η[A.toOver] (q ≫ j) := by
    rw [Category.comp_id, hqj]
    exact hF.flip
  have hRight : IsPullback (𝟙 U) η[I.toOver] η[A.toOver] j :=
    IsPullback.of_horiz_isIso_mono ⟨by simp [U]⟩
  have hSquare : toUnit C.toOver ≫ η[I.toOver] = i ≫ q := by
    apply (cancel_mono j).mp
    rw [Category.assoc, IsMonHom.one_hom j, Category.assoc, hqj, hKill]
    rfl
  exact ⟨I, q, hq, hSurj, (hOuter.of_right hSquare hRight).flip⟩

end
end GonalityDensity

#print axioms GonalityDensity.exists_grpObj_abelianHom_image
#print axioms GonalityDensity.exists_surjective_abelianImage_factorization

#print axioms GonalityDensity.exists_abelianQuotient_of_ambient_connectedKernel
