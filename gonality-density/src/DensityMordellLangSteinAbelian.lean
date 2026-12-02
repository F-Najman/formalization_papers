import DensityMordellLangNormalizationBaseChange
import DensityMordellLangSteinOverField
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# The Stein factorization of a smooth surjective abelian homomorphism

The homomorphism itself is an fpqc cover of its target. After pulling it
back along that cover, its kernel pair is a product with the kernel. The
relative normalization over the field and smooth descent therefore suffice.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Relative normalization gives the canonical geometrically connected
finite étale factorization of a smooth surjective homomorphism of abelian
varieties over a perfect field. -/
theorem hasFiniteEtaleNormalizationFactors_abelianHom [PerfectField k]
    {J A : AbelianVariety k} (f : J.toOver ⟶ A.toOver) [IsMonHom f]
    [IsProper f.left] [Smooth f.left] [Surjective f.left] :
    HasFiniteEtaleNormalizationFactors f.left := by
  let K := pullback f η[A.toOver]
  let i : K ⟶ J.toOver := pullback.fst f η[A.toOver]
  let e : K ⟶ U := pullback.snd f η[A.toOver]
  have h1 : IsPullback i e f η[A.toOver] := IsPullback.of_hasPullback _ _
  have hS := h1.map (Over.forget B)
  have he : e.left = K.hom := by
    let g : K.left ⟶ B := e.left
    have hw := e.w
    change g ≫ 𝟙 B = K.hom at hw
    rw [Category.comp_id] at hw
    exact hw
  have hKS : Smooth K.hom := he ▸ MorphismProperty.of_isPullback (P := @Smooth) hS
    (inferInstanceAs (Smooth f.left))
  have hKP : IsProper K.hom := he ▸ MorphismProperty.of_isPullback (P := @IsProper) hS
    (inferInstanceAs (IsProper f.left))
  have hK : HasFiniteEtaleNormalizationFactors K.hom := normalization_factors_of_smooth_proper_over_field K.hom
  have hProd : HasFiniteEtaleNormalizationFactors (pullback.snd K.hom J.toOver.hom) :=
    hasFiniteEtaleNormalizationFactors_pullback K.hom J.toOver.hom hK
  have hPB : IsPullback i (toUnit K) f η[A.toOver] :=
    toUnit_unique e (toUnit K) ▸ h1
  have hKernelPair := (isPullback_mul_of_isPullback_one f i hPB).map (Over.forget B)
  let z := hKernelPair.isoPullback
  let s := pullback.snd f.left f.left
  let t := pullback.snd K.hom J.toOver.hom
  have hz : z.hom ≫ s = t := by
    exact hKernelPair.isoPullback_hom_snd
  have hz' : z.inv ≫ t = s := by rw [← hz, Iso.inv_hom_id_assoc]
  have hPull : HasFiniteEtaleNormalizationFactors s :=
    hasFiniteEtaleNormalizationFactors_of_iso_source s t z.symm hz' hProd
  exact hasFiniteEtaleNormalizationFactors_of_smooth_cover f.left f.left hPull

set_option backward.isDefEq.respectTransparency false in
/-- A smooth surjective abelian homomorphism that kills a subvariety of at
least the dimension of its identity fibre gives the ordinary quotient by
that subvariety after taking its canonical relative normalization. -/
theorem exists_abelianQuotient_of_smooth_surjective_ambientHom [PerfectField k]
    {J C A : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    (f : J.toOver ⟶ A.toOver) [IsMonHom f] [Smooth f.left] [Surjective f.left]
    (hKill : i ≫ f = 1)
    (hDim : topologicalKrullDim (pullback f η[A.toOver]).left ≤ C.dim) :
    ∃ (I : AbelianVariety k) (q : J.toOver ⟶ I.toOver) (_ : IsMonHom q),
      Surjective q.left ∧ IsPullback i (toUnit C.toOver) q η[I.toOver] := by
  have hP : IsProper f.left := by
    have hf : IsProper (f.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp _ A.toOver.hom
  have hF := hasFiniteEtaleNormalizationFactors_abelianHom f
  let P : Over B := Over.mk (f.left.fromNormalization ≫ A.toOver.hom)
  let r : P ⟶ A.toOver := Over.homMk f.left.fromNormalization
  let q : J.toOver ⟶ P := Over.homMk f.left.toNormalization (by
    change f.left.toNormalization ≫ f.left.fromNormalization ≫ A.toOver.hom = J.toOver.hom
    rw [← Category.assoc, f.left.toNormalization_fromNormalization, Over.w])
  have hQR : q ≫ r = f := Over.OverMorphism.ext f.left.toNormalization_fromNormalization
  have hConn : GeometricallyConnected q.left := hF.1
  have hFin : IsFinite r.left := hF.2.1
  have hEt : Etale r.left := hF.2.2
  have hMon : IsMonHom (q ≫ r) := hQR.symm ▸ inferInstanceAs (IsMonHom f)
  have hSm : Smooth (q ≫ r).left := hQR.symm ▸ inferInstanceAs (Smooth f.left)
  let e := (Over.forget B).mapIso (pullback.congrHom hQR (rfl : η[A.toOver] = η[A.toOver]))
  have hDimQR : topologicalKrullDim (pullback (q ≫ r) η[A.toOver]).left ≤ C.dim := by
    calc
      topologicalKrullDim (pullback (q ≫ r) η[A.toOver]).left =
          topologicalKrullDim (pullback f η[A.toOver]).left :=
        IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph
      _ ≤ C.dim := hDim
  exact exists_abelianQuotient_of_stein_factor i P q r (by rwa [hQR]) hDimQR

/-- A family of suitable smooth surjective homomorphisms suffices to
construct all abelian subvariety quotients, with no separate Stein input. -/
theorem abelianSubvarietySchemeQuotients_of_smooth_surjective_ambientMaps [PerfectField k]
    (hMaps : ∀ (J C : AbelianVariety k) (i : C.toOver ⟶ J.toOver),
      IsMonHom i → IsClosedImmersion i.left →
        ∃ (A : AbelianVariety k) (f : J.toOver ⟶ A.toOver) (_ : IsMonHom f),
          Smooth f.left ∧ Surjective f.left ∧ i ≫ f = 1 ∧
            topologicalKrullDim (pullback f η[A.toOver]).left ≤ C.dim) :
    AbelianSubvarietySchemeQuotients k := by
  intro J C i hMon hClosed
  obtain ⟨A, f, hMonF, hSm, hSurj, hKill, hDim⟩ := hMaps J C i hMon hClosed
  exact exists_abelianQuotient_of_smooth_surjective_ambientHom i f hKill hDim

end
end GonalityDensity

#print axioms GonalityDensity.hasFiniteEtaleNormalizationFactors_abelianHom
#print axioms GonalityDensity.exists_abelianQuotient_of_smooth_surjective_ambientHom
#print axioms GonalityDensity.abelianSubvarietySchemeQuotients_of_smooth_surjective_ambientMaps
