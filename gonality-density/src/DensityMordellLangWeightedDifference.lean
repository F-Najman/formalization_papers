import DensityMordellLangFiniteIsogeny
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# The weighted adjacent-difference morphism

Taking the finite multiplication-by-weight images preserves dimension
and finite stabilizer. The adjacent-difference map on those images has
a finite fibre, which lifts back through the finite factor maps.
-/

open CategoryTheory Limits AlgebraicGeometry Set
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver
local notation "U" => 𝟙_ (Over B)

private theorem finite_sections_of_isFinite_overField (X : Over B) [IsFinite X.hom] :
    Finite (U ⟶ X) := by
  have hFinite : Finite X.left := Finite.of_finite_univ
    ((X.hom.finite_preimage_singleton (IsLocalRing.closedPoint k)).subset
      fun x _ => Subsingleton.elim (X.hom x) _)
  exact Finite.of_injective evaluateSection (evaluateSection_injective_of_field X)

private theorem finite_preimage_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {S : Set Y} (hS : S.Finite) : (f ⁻¹' S).Finite := by
  have hEq : f ⁻¹' S = ⋃ y ∈ S, f ⁻¹' {y} := by
    ext x
    simp
  rw [hEq]
  exact hS.biUnion fun y _ => f.finite_preimage_singleton y

set_option backward.isDefEq.respectTransparency false in
/-- A finite fibre of a map from a product stays finite after taking
finite covers of the factors, provided the pulled-back map is proper. -/
theorem finite_geometricFibre_of_finite_factor_maps [IsAlgClosed k]
    {X Y : Fin (n + 1) → Over B} {T : Over B} (a : ∀ i, X i ⟶ Y i)
    [∀ i, IsFinite (a i).left] (d : (∏ᶜ Y) ⟶ T) (s : U ⟶ T)
    [IsFinite (pullback d s).hom] [IsProper (Limits.Pi.map a ≫ d).left] :
    IsFinite (pullback (Limits.Pi.map a ≫ d) s).hom := by
  let F := pullback (Limits.Pi.map a ≫ d) s
  let F' := pullback d s
  let p := pullback.fst (Limits.Pi.map a ≫ d) s
  let p' := pullback.fst d s
  let q : F ⟶ F' :=
    pullback.lift (p ≫ Limits.Pi.map a) (pullback.snd (Limits.Pi.map a ≫ d) s)
      (by rw [Category.assoc, pullback.condition])
  have hProj : q ≫ p' = p ≫ Limits.Pi.map a := pullback.lift_fst _ _ _
  have hFinF' : Finite (U ⟶ F') := finite_sections_of_isFinite_overField F'
  let R (i : Fin (n + 1)) : Set (Y i).left :=
    Set.range (fun z : U ⟶ F' => evaluateSection (z ≫ p' ≫ Pi.π Y i))
  let S (i : Fin (n + 1)) : Set (X i).left := (a i).left ⁻¹' R i
  have hS (i : Fin (n + 1)) : Finite (S i) :=
    (finite_preimage_of_finite (a i).left (Set.finite_range _)).to_subtype
  let f (z : U ⟶ F) (i : Fin (n + 1)) : S i :=
    ⟨evaluateSection (z ≫ p ≫ Pi.π X i), by
      refine ⟨z ≫ q, ?_⟩
      have he : (z ≫ q) ≫ p' ≫ Pi.π Y i = ((z ≫ p) ≫ Pi.π X i) ≫ a i := by
        calc
          _ = z ≫ (q ≫ p') ≫ Pi.π Y i := by simp only [Category.assoc]
          _ = _ := by rw [hProj]; simp only [Category.assoc, Limits.Pi.map_π]
      exact (congrArg evaluateSection he).trans (evaluateSection_comp _ _)⟩
  have hInj : Function.Injective f := by
    intro z t h
    apply pullback.hom_ext
    · apply Pi.hom_ext
      intro i
      apply evaluateSection_injective_of_field (X i)
      exact congrArg (fun y : ∀ j, S j => (y i).val) h
    · exact toUnit_unique _ _
  have hFinF : Finite (U ⟶ F) := Finite.of_injective f hInj
  have hProperF : IsProper F.hom := by
    have hCart := (IsPullback.of_hasPullback (Limits.Pi.map a ≫ d) s).map (Over.forget B)
    have hProperP : IsProper (pullback.snd (Limits.Pi.map a ≫ d) s).left :=
      MorphismProperty.of_isPullback (P := @IsProper) hCart
        (inferInstanceAs (IsProper (Limits.Pi.map a ≫ d).left))
    have hB : IsProper (U).hom := by
      rw [Over.tensorUnit_hom]
      exact MorphismProperty.of_isIso @IsProper (𝟙 B)
    rw [← Over.w (pullback.snd (Limits.Pi.map a ≫ d) s)]
    infer_instance
  exact finite_of_proper_and_finite_geometric_sections F

/-- Adjacent differences of coordinates multiplied by integer weights. -/
def weightedAbelianDifference {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    (w : Fin (n + 1) → ℕ) : (∏ᶜ X) ⟶ (∏ᶜ fun _ : Fin n => G) :=
  variedAbelianDifference (fun i => e i ≫ ((𝟙 G) ^ w i))

private theorem weightedAbelianDifference_eq_of_factorization
    {X Y : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G) (w : Fin (n + 1) → ℕ)
    (a : ∀ i, X i ⟶ Y i) (j : ∀ i, Y i ⟶ G)
    (h : ∀ i, a i ≫ j i = e i ≫ ((𝟙 G) ^ w i)) :
    weightedAbelianDifference e w = Limits.Pi.map a ≫ variedAbelianDifference j := by
  apply Pi.hom_ext
  intro i
  rw [weightedAbelianDifference, variedAbelianDifference, Pi.lift_comp_π,
    Category.assoc, variedAbelianDifference, Pi.lift_comp_π, GrpObj.comp_div]
  simp only [Pi.map_π_assoc, h]

private theorem range_toImage_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    Set.range f.imageι = Set.range f := by
  have h : Surjective f.toImage := ⟨f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range⟩
  calc
    Set.range f.imageι = Set.range (f.toImage ≫ f.imageι) := by
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, f.toImage.surjective.range_eq,
        Set.image_univ]
    _ = Set.range f := by rw [f.toImage_imageι]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The weighted adjacent-difference map has a finite scheme-theoretic
fibre when the weights are invertible and the geometric stabilizers
of the factors are finite. -/
theorem exists_finite_fibre_weightedAbelianDifference [IsAlgClosed k]
    {X : Fin (n + 1) → Over B} (e : ∀ i, X i ⟶ G)
    [∀ i, IsClosedImmersion (e i).left]
    (w : Fin (n + 1) → ℕ) (hw : ∀ i, IsUnit (w i : k))
    (x₀ : U ⟶ X 0) (hDim : topologicalKrullDim (X 0).left ≤ (n : WithBot ℕ∞))
    (hIrr : ∀ i : Fin n, IsIrreducible (Set.range (e i.succ).left))
    (hStab : ∀ i : Fin n, (translationStabilizerLocus J (Set.range (e i.succ).left)).Finite) :
    ∃ s : U ⟶ ∏ᶜ X, IsFinite (pullback (weightedAbelianDifference e w)
      (s ≫ weightedAbelianDifference e w)).hom := by
  let q (i : Fin (n + 1)) : G ⟶ G := (𝟙 G) ^ w i
  let g (i : Fin (n + 1)) : X i ⟶ G := e i ≫ q i
  have hQ (i) : IsFinite (q i).left := finite_npow_abelianVariety J (w i) (hw i)
  have hG (i) : IsFinite (g i).left := by
    change IsFinite ((e i).left ≫ (q i).left)
    infer_instance
  let Y (i : Fin (n + 1)) : Over B := Over.mk ((g i).left.imageι ≫ J.toOver.hom)
  let j (i : Fin (n + 1)) : Y i ⟶ G := Over.homMk (g i).left.imageι rfl
  let a (i : Fin (n + 1)) : X i ⟶ Y i := Over.homMk (g i).left.toImage (by
    change (g i).left.toImage ≫ (g i).left.imageι ≫ J.toOver.hom = (X i).hom
    rw [← Category.assoc, (g i).left.toImage_imageι, Over.w])
  have hj (i) : IsClosedImmersion (j i).left := inferInstanceAs (IsClosedImmersion (g i).left.imageι)
  have ha (i) : a i ≫ j i = g i := Over.OverMorphism.ext (g i).left.toImage_imageι
  have haFin (i) : IsFinite (a i).left := by
    have h : IsFinite ((a i).left ≫ (j i).left) := by simpa only [← Over.comp_left, ha] using hG i
    exact IsFinite.of_comp (a i).left (j i).left
  have haSurj (i) : Surjective (a i).left := ⟨(g i).left.toImage_surjective_of_isClosed_range
    (g i).left.isClosedMap.isClosed_range⟩
  have hyDim : topologicalKrullDim (Y 0).left ≤ (n : WithBot ℕ∞) := by
    rwa [← (a 0).left.topologicalKrullDim_eq_of_isClosedMap_of_surjective (a 0).left.isClosedMap]
  have hRange (i) : Set.range (j i).left = (q i).left '' Set.range (e i).left := by
    change Set.range (g i).left.imageι = _
    rw [range_toImage_eq]
    simp only [g, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hyIrr (i : Fin n) : IsIrreducible (Set.range (j i.succ).left) := by
    rw [hRange]
    exact (hIrr i).image _ (q i.succ).left.continuous.continuousOn
  have hyStab (i : Fin n) :
      (translationStabilizerLocus J (Set.range (j i.succ).left)).Finite := by
    rw [hRange]
    exact finite_translationStabilizerLocus_npow_image J (w i.succ) (hw i.succ) _
      (e i.succ).left.isClosedEmbedding.isClosed_range (hIrr i) (hStab i)
  obtain ⟨sY, hFin⟩ :=
    exists_finite_fibre_variedAbelianDifference j (x₀ ≫ a 0) hyDim hyIrr hyStab
  choose sX hsX using fun i => exists_geometric_lift_section_surjective
    (a i) (sY ≫ Pi.π Y i)
  let s : U ⟶ ∏ᶜ X := Pi.lift sX
  have hs : s ≫ Limits.Pi.map a = sY := by
    apply Pi.hom_ext
    intro i
    change (Pi.lift sX ≫ Limits.Pi.map a) ≫ Pi.π Y i = sY ≫ Pi.π Y i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]
    exact hsX i
  have hMap : weightedAbelianDifference e w = Limits.Pi.map a ≫ variedAbelianDifference j :=
    weightedAbelianDifference_eq_of_factorization e w a j ha
  have hProper : IsProper (weightedAbelianDifference e w).left :=
    isProper_variedAbelianDifference_of_proper_factors g (fun i => by
      rw [← Over.w (e i)]
      infer_instance)
  let d := variedAbelianDifference j
  let f := Limits.Pi.map a ≫ d
  have hf : IsProper f.left :=
    (congrArg (fun d : (∏ᶜ X) ⟶ _ => IsProper d.left) hMap).mp hProper
  have hF : IsFinite (pullback f (sY ≫ d)).hom :=
    finite_geometricFibre_of_finite_factor_maps a d (sY ≫ d)
  have hSec : s ≫ f = sY ≫ d := by
    change s ≫ Limits.Pi.map a ≫ d = _
    rw [← Category.assoc, hs]
  have hFs : IsFinite (pullback f (s ≫ f)).hom := by
    exact (congrArg (fun t : U ⟶ _ => IsFinite (pullback f t).hom) hSec).mpr hF
  exact ⟨s, (congrArg (fun a : (∏ᶜ X) ⟶ _ =>
    IsFinite (pullback a (s ≫ a)).hom) hMap).mpr hFs⟩

end
end GonalityDensity

#print axioms GonalityDensity.finite_geometricFibre_of_finite_factor_maps
#print axioms GonalityDensity.exists_finite_fibre_weightedAbelianDifference
