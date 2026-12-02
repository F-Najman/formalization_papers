import DensityMordellLangSteinGroup

/-!
# Group law on a faithfully flat scheme classifying cosets

An effective epimorphism that detects membership in the same subgroup
coset on all tests descends the ambient group law. This constructs an
abelian-variety quotient from a faithfully flat schematic classifier.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

section Categorical

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {C J P : D} [GrpObj C] [GrpObj J] [IsCommMonObj J]
  (i : C ⟶ J) [IsMonHom i] (q : J ⟶ P)

private def SameCoset : Prop := ∀ {X : D} (x y : X ⟶ J),
  x ≫ q = y ≫ q ↔ ∃ c : X ⟶ C, x = (c ≫ i) * y

set_option backward.isDefEq.respectTransparency false in
private theorem coset_compatible_multiplication (hCoset : SameCoset i q)
    {X : D} (a b : X ⟶ J ⊗ J) (h : a ≫ (q ⊗ₘ q) = b ≫ (q ⊗ₘ q)) :
    a ≫ μ[J] ≫ q = b ≫ μ[J] ≫ q := by
  let a₁ := a ≫ fst J J
  let a₂ := a ≫ snd J J
  let b₁ := b ≫ fst J J
  let b₂ := b ≫ snd J J
  have h₁ : a₁ ≫ q = b₁ ≫ q := by
    simpa only [a₁, b₁, Category.assoc, tensorHom_fst] using congrArg (· ≫ fst P P) h
  have h₂ : a₂ ≫ q = b₂ ≫ q := by
    simpa only [a₂, b₂, Category.assoc, tensorHom_snd] using congrArg (· ≫ snd P P) h
  obtain ⟨c₁, hc₁⟩ := (hCoset a₁ b₁).mp h₁
  obtain ⟨c₂, hc₂⟩ := (hCoset a₂ b₂).mp h₂
  have ha : a = lift a₁ a₂ := by apply CartesianMonoidalCategory.hom_ext <;> simp [a₁, a₂]
  have hb : b = lift b₁ b₂ := by apply CartesianMonoidalCategory.hom_ext <;> simp [b₁, b₂]
  simp only [← Category.assoc]
  apply (hCoset (a ≫ μ[J]) (b ≫ μ[J])).mpr
  refine ⟨c₁ * c₂, ?_⟩
  rw [ha, hb, ← CategoryTheory.Hom.mul_def, ← CategoryTheory.Hom.mul_def,
    MonObj.mul_comp, hc₁, hc₂, _root_.mul_mul_mul_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem coset_compatible_inversion (hCoset : SameCoset i q)
    {X : D} (a b : X ⟶ J) (h : a ≫ q = b ≫ q) :
    a ≫ ι[J] ≫ q = b ≫ ι[J] ≫ q := by
  obtain ⟨c, hc⟩ := (hCoset a b).mp h
  simp only [← Category.assoc]
  apply (hCoset a⁻¹ b⁻¹).mpr
  refine ⟨c⁻¹, ?_⟩
  rw [hc, mul_inv_rev, mul_comm, GrpObj.inv_comp]

/-- The represented coset classifier descends the multiplication and inversion
whenever its first two powers are effective epimorphisms. -/
theorem exists_grpObj_of_coset_classifier [EffectiveEpi q] [EffectiveEpi (q ⊗ₘ q)]
    [Epi (𝟙 (𝟙_ D) ⊗ₘ q)] [Epi (q ⊗ₘ 𝟙 (𝟙_ D))]
    [Epi ((q ⊗ₘ q) ⊗ₘ q)] (hCoset : SameCoset i q) :
    ∃ G : GrpObj P, letI := G; IsMonHom q := by
  let m := EffectiveEpi.desc (q ⊗ₘ q) (μ[J] ≫ q) (coset_compatible_multiplication i q hCoset)
  let n := EffectiveEpi.desc q (ι[J] ≫ q) (coset_compatible_inversion i q hCoset)
  exact exists_grpObj_of_descended_operations q m n
    (EffectiveEpi.fac _ _ _) (EffectiveEpi.fac _ _ _)

set_option backward.isDefEq.respectTransparency false in
omit [GrpObj C] [IsMonHom i] in
/-- Equality of cosets on all tests identifies the scheme-theoretic
identity fibre with the original subgroup. -/
theorem isPullback_one_of_coset_classifier [GrpObj P] [IsMonHom q] [Mono i]
    (hCoset : SameCoset i q) : IsPullback i (toUnit C) q η[P] := by
  have hi : i ≫ q = (1 : C ⟶ J) ≫ q := by
    apply (hCoset i 1).mpr
    exact ⟨𝟙 C, by simp⟩
  have hi' : i ≫ q = toUnit C ≫ η[P] := by
    rw [hi, CategoryTheory.Hom.one_def, Category.assoc, IsMonHom.one_hom q]
  refine IsPullback.of_isLimit' ⟨hi'⟩ ?_
  have hs (s : PullbackCone q η[P]) : ∃ c : s.pt ⟶ C, s.fst = c ≫ i := by
    have h : s.fst ≫ q = (1 : s.pt ⟶ J) ≫ q := by
      rw [CategoryTheory.Hom.one_def, Category.assoc, IsMonHom.one_hom q, s.condition,
        toUnit_unique s.snd (toUnit s.pt)]
    obtain ⟨c, hc⟩ := (hCoset s.fst 1).mp h
    exact ⟨c, by simpa only [_root_.mul_one] using hc⟩
  choose c hc using hs
  exact PullbackCone.IsLimit.mk _ c (fun s ↦ (hc s).symm)
    (fun s ↦ toUnit_unique _ _) (fun s a ha _ ↦ (cancel_mono i).mp (ha.trans (hc s)))

end Categorical

section Schemes

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "U" => 𝟙_ (Over B)

set_option backward.isDefEq.respectTransparency false in
theorem effectiveEpi_tensor_of_fppf {X Y X' Y' : Over B}
    (f : X ⟶ Y) (g : X' ⟶ Y')
    [Flat f.left] [Flat g.left] [Surjective f.left] [Surjective g.left]
    [LocallyOfFinitePresentation f.left] [LocallyOfFinitePresentation g.left] :
    EffectiveEpi (f ⊗ₘ g) := by
  have : Flat (f ⊗ₘ g).left := morphismProperty_tensorHom_left (@Flat) f g inferInstance inferInstance
  have : Surjective (f ⊗ₘ g).left :=
    morphismProperty_tensorHom_left (@Surjective) f g inferInstance inferInstance
  have : LocallyOfFinitePresentation (f ⊗ₘ g).left :=
    morphismProperty_tensorHom_left (@LocallyOfFinitePresentation) f g inferInstance inferInstance
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A proper fppf scheme classifier of subgroup cosets is the ordinary
abelian-variety quotient, including the identity fibre on all tests. -/
theorem exists_abelianQuotient_of_fppf_coset_classifier [PerfectField k]
    {J C : AbelianVariety k} (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    (P : Over B) [IsProper P.hom] (q : J.toOver ⟶ P)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (hCoset : ∀ {X : Over B} (x y : X ⟶ J.toOver),
      x ≫ q = y ≫ q ↔ ∃ c : X ⟶ C.toOver, x = (c ≫ i) * y) :
    ∃ (A : AbelianVariety k) (r : J.toOver ⟶ A.toOver) (_ : IsMonHom r),
      Surjective r.left ∧ IsPullback i (toUnit C.toOver) r η[A.toOver] := by
  have : EffectiveEpi q := inferInstance
  have : EffectiveEpi (q ⊗ₘ q) := effectiveEpi_tensor_of_fppf q q
  have : Flat (q ⊗ₘ q).left :=
    morphismProperty_tensorHom_left (@Flat) q q inferInstance inferInstance
  have : Surjective (q ⊗ₘ q).left :=
    morphismProperty_tensorHom_left (@Surjective) q q inferInstance inferInstance
  have : LocallyOfFinitePresentation (q ⊗ₘ q).left :=
    morphismProperty_tensorHom_left (@LocallyOfFinitePresentation) q q inferInstance inferInstance
  have : EffectiveEpi ((q ⊗ₘ q) ⊗ₘ q) := effectiveEpi_tensor_of_fppf (q ⊗ₘ q) q
  let idU : U ⟶ U := 𝟙 U
  have hIdFlat : Flat idU.left := by change Flat (𝟙 B); infer_instance
  have hIdSurj : Surjective idU.left := by change Surjective (𝟙 B); infer_instance
  have hIdFP : LocallyOfFinitePresentation idU.left := by
    change LocallyOfFinitePresentation (𝟙 B)
    infer_instance
  have : EffectiveEpi (𝟙 U ⊗ₘ q) := effectiveEpi_tensor_of_fppf (𝟙 U) q
  have : EffectiveEpi (q ⊗ₘ 𝟙 U) := effectiveEpi_tensor_of_fppf q (𝟙 U)
  obtain ⟨G, hq⟩ := exists_grpObj_of_coset_classifier i q hCoset
  let : GrpObj P := G
  have hSmoothComp : Smooth (q.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have hSmooth : Smooth P.hom := Smooth.of_comp_surjective q.left P.hom
  have hReduced : IsReduced P.left := P.hom.isReduced_of_smooth
  have hGeomReduced : GeometricallyReduced P.hom := geometricallyReduced_of_perfectField P.hom
  have hGeomIrrComp : GeometricallyIrreducible (q.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have hGeomIrr : GeometricallyIrreducible P.hom :=
    GeometricallyIrreducible.of_comp_of_surjective q.left P.hom
  let A : AbelianVariety k := ⟨P, G, inferInstance,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible P.hom⟩
  have hMono : Mono i.left := inferInstance
  have : Mono i := Over.mono_of_mono_left i
  exact ⟨A, q, hq, inferInstance, isPullback_one_of_coset_classifier i q hCoset⟩

end Schemes

#print axioms exists_grpObj_of_coset_classifier
#print axioms isPullback_one_of_coset_classifier
#print axioms exists_abelianQuotient_of_fppf_coset_classifier

end
end GonalityDensity
