import DensityCubeAffinePicardFibreSpread
import DensityCubePrincipalAffineFibrePicard
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Spreading the Picard trivialization on a principal affine parameter product -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A line-bundle class on the product with a principal affine-space open
is trivial above some nonempty open of the integral base. -/
theorem exists_trivial_lineBundleClass_on_principalAffine_product_preimage
    {k : Type u} [Field k] {d : ℕ} (a : MvPolynomial (Fin d) k) (ha : a ≠ 0)
    {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (.of k)) :
    let b := Spec.algebraMap k (Localization.Away a)
    let g := pullback.snd b f
    ∀ c : LineBundleClass (pullback b f),
      ∃ U : Y.Opens, (U : Set Y).Nonempty ∧
        LineBundleClass.pullback (g ⁻¹ᵁ U).ι c = 1 := by
  intro b g c
  obtain ⟨U, hU, hη, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  have hb : IsAffineHom b := isAffineHom_of_isAffine b
  have hg : IsAffineHom g := MorphismProperty.pullback_snd b f hb
  let W := g ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage g
  let R := Γ(Y,U)
  let B := Γ((pullback b f : Scheme),W)
  letI : Nonempty U := ⟨⟨_,hη⟩⟩
  have hR : IsDomain R := IsIntegral.component_integral U
  let s : Spec B ⟶ Spec R := hW.isoSpec.inv ≫ g ∣_ U ≫ hU.isoSpec.hom
  obtain ⟨φ,hφ⟩ := Spec.map_surjective s
  letI : Algebra R B := φ.hom.toAlgebra
  have hs : s = Spec.algebraMap R B := hφ.symm
  let j : Spec B ⟶ pullback b f := hW.fromSpec
  let e : Spec R ⟶ Spec (.of k) := hU.fromSpec ≫ f
  have sq : IsPullback s (j ≫ pullback.fst b f) e b := by
    have H := (isPullback_morphismRestrict g U).paste_vert (IsPullback.of_hasPullback b f).flip
    exact H.of_iso hW.isoSpec hU.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp [s]) (by simp [j] <;> rfl) (by simp [e]) (by simp)
  let K := FractionRing R
  let l := Spec.algebraMap R K
  let η₀ := pullback.fst (Spec.algebraMap R B) l
  let c₀ := LineBundleClass.pullback j c
  have hη₀ : LineBundleClass.pullback η₀ c₀ = 1 := by
    have sq' := (IsPullback.of_hasPullback (Spec.algebraMap R B) l).flip
    have H : IsPullback (pullback.snd (Spec.algebraMap R B) l)
        (η₀ ≫ j ≫ pullback.fst b f) (l ≫ e) b := by
      simpa only [Category.assoc] using sq'.paste_vert (hs ▸ sq)
    let E := H.isoPullback
    letI hPic : Subsingleton (LineBundleClass (pullback (l ≫ e) b)) :=
      subsingleton_lineBundleClass_principalAffine_pullback_of_spec a ha (l ≫ e)
    letI : Subsingleton (LineBundleClass (pullback (Spec.algebraMap R B) l)) :=
      (LineBundleClass.pullbackEquiv E).symm.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨r,hr,hTriv⟩ :=
    exists_pullback_affinePrincipal_eq_one_of_affineLocalization
      (C := K) R⁰ c₀ hη₀
  let l' := Spec.algebraMap R (Localization.Away r)
  let a' := pullback.fst (Spec.algebraMap R B) l'
  let U' := hU.fromSpec ''ᵁ l'.opensRange
  have hne : (U' : Set Y).Nonempty := by
    have hr' : r ≠ 0 := by simpa using hr
    let x : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
    have hx : x ∈ l'.opensRange := by
      change x ∈ (Spec.map _).opensRange
      rw [Scheme.Hom.opensRange_localizationAway]
      exact hr'
    exact ⟨hU.fromSpec x, ⟨x,hx,rfl⟩⟩
  have hcomp : j ≫ g = s ≫ hU.fromSpec := by
    change (hW.isoSpec.inv ≫ W.ι) ≫ g = _
    simp only [s,Category.assoc,IsAffineOpen.isoSpec_hom_fromSpec,morphismRestrict_ι]
    rfl
  have hEq : Set.range (a' ≫ j) = Set.range (g ⁻¹ᵁ U').ι := by
    rw [Scheme.Opens.range_ι]
    change _ = (g ⁻¹ᵁ U' : Set (pullback b f : Scheme))
    -- The open image of the principal localization base changes to its preimage.
    rw [show Set.range (a' ≫ j) = j '' Set.range a' by
      simp only [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]
      rfl]
    rw [IsOpenImmersion.range_pullbackFst,← hs]
    change j '' (s ⁻¹ᵁ l'.opensRange : Set (Spec B)) = _
    -- The affine square over the chosen chart identifies the image in the product.
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨s y,hy,congrFun (congrArg (fun q : Spec B ⟶ Y => ⇑q) hcomp).symm y⟩
    · rintro ⟨y,hy,he⟩
      change hU.fromSpec y = g x at he
      have hw : x ∈ (W : Set (pullback b f : Scheme)) := by
        change g x ∈ (U : Set Y)
        rw [← he, ← hU.range_fromSpec]
        exact ⟨y,rfl⟩
      rw [← hW.range_fromSpec] at hw
      obtain ⟨z,hz⟩ := hw
      have hs' : s z = y := by
        apply hU.fromSpec.isOpenEmbedding.injective
        change (s ≫ hU.fromSpec) z = _
        rw [← hcomp,Scheme.Hom.comp_apply,hz,← he]
      have hzmem : s z ∈ l'.opensRange := by rw [hs']; exact hy
      exact ⟨z,hzmem,hz⟩
  let iso := IsOpenImmersion.isoOfRangeEq (a' ≫ j) (g ⁻¹ᵁ U').ι hEq
  refine ⟨U',hne,(LineBundleClass.pullbackEquiv iso).injective ?_⟩
  change LineBundleClass.pullback iso.hom
      (LineBundleClass.pullback (g ⁻¹ᵁ U').ι c) =
    LineBundleClass.pullback iso.hom 1
  rw [LineBundleClass.pullback_comp, IsOpenImmersion.isoOfRangeEq_hom_fac,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_one]
  exact hTriv

#print axioms exists_trivial_lineBundleClass_on_principalAffine_product_preimage

end
end GonalityDensity
