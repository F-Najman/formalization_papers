import DensityPicardClasses
import DensityAbelFamily
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.Order.Preorder.Finite

/-!
# The rational Mordell–Lang input to Lemma 4.1

The arithmetic input is the finite-coset-cover formulation for rational points on a
closed subvariety of an abelian variety. From this cover one obtains a positive-dimensional
abelian translate with dense rational points in the degree component of the Picard scheme.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

section RationalPoints

variable {K : Type u} [Field K]

/-- The underlying points of the rational sections of a scheme over a field. -/
def rationalPointSet (P : Over (Spec (.of K))) : Set P.left :=
  Set.range (fun a : 𝟙_ (Over (Spec (.of K))) ⟶ P ↦ a.left (IsLocalRing.closedPoint K))

private theorem mem_image_rationalPointSet_of_mem_range
    {P Q : Over (Spec (.of K))} (j : P ⟶ Q) [IsClosedImmersion j.left]
    {x : Q.left} (hx : x ∈ rationalPointSet Q) (hj : x ∈ Set.range j.left) :
    x ∈ j.left '' rationalPointSet P := by
  obtain ⟨s, rfl⟩ := hx
  let s₀ : Spec (.of K) ⟶ Q.left := s.left
  have hs : Set.range s₀ ⊆ Set.range j.left := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact hj
  obtain ⟨w, hw, -⟩ := existsUnique_lift_closedImmersion_of_range_subset s₀ j.left hs
  let q : 𝟙_ (Over (Spec (.of K))) ⟶ P := Over.homMk w (by
    rw [← Over.w j, ← Category.assoc, hw]
    exact Over.w s)
  exact ⟨w (IsLocalRing.closedPoint K), ⟨q, rfl⟩,
    congrArg (fun g : Spec (.of K) ⟶ Q.left ↦ g (IsLocalRing.closedPoint K)) hw⟩

private theorem dense_rationalPointSet_of_closure_inter_range
    {P Q : Over (Spec (.of K))} (j : P ⟶ Q) [IsClosedImmersion j.left]
    {S : Set Q.left} (hS : S ⊆ rationalPointSet Q)
    (hclosure : closure (S ∩ Set.range j.left) = Set.range j.left) :
    Dense (rationalPointSet P) := by
  have hsub : S ∩ Set.range j.left ⊆ j.left '' closure (rationalPointSet P) := by
    intro x hx
    exact Set.image_mono subset_closure
      (mem_image_rationalPointSet_of_mem_range j (hS hx.1) hx.2)
  have hc : Set.range j.left ⊆ j.left '' closure (rationalPointSet P) := by
    rw [← hclosure]
    exact closure_minimal hsub (j.left.isClosedEmbedding.isClosedMap _ isClosed_closure)
  intro y
  obtain ⟨z, hz, heq⟩ := hc (Set.mem_range_self y)
  exact j.left.isClosedEmbedding.injective heq ▸ hz

end RationalPoints

section CosetCover

variable {K : Type u} [Field K]

/-- A rational translate of an abelian subvariety. -/
structure RationalAbelianCoset (J : AbelianVariety K) where
  A : AbelianVariety K
  inclusion : A.toOver ⟶ J.toOver
  isMonHom : IsMonHom inclusion
  isClosedImmersion : IsClosedImmersion inclusion.left
  origin : 𝟙_ (Over (Spec (.of K))) ⟶ J.toOver

attribute [instance] RationalAbelianCoset.isMonHom RationalAbelianCoset.isClosedImmersion

/-- Inclusion of the coset into the abelian variety. -/
def RationalAbelianCoset.embedding {J : AbelianVariety K} (c : RationalAbelianCoset J) :
    c.A.toOver ⟶ J.toOver := c.inclusion ≫ (leftTranslation c.origin).hom

instance {J : AbelianVariety K} (c : RationalAbelianCoset J) :
    IsClosedImmersion c.embedding.left := by
  change IsClosedImmersion (c.inclusion.left ≫ (leftTranslation c.origin).hom.left)
  let e := (Over.forget (Spec (.of K))).mapIso (leftTranslation c.origin)
  have : IsIso (leftTranslation c.origin).hom.left := inferInstanceAs (IsIso e.hom)
  infer_instance

/-- The arithmetic input of Mordell–Lang: rational points of a closed subset of `J` are
covered by finitely many rational abelian cosets lying in that subset. -/
def MordellLangRationalCosetCover (J : AbelianVariety K) : Prop :=
  ∀ Z : Set J.toScheme, IsClosed Z →
    ∃ (n : ℕ) (c : Fin n → RationalAbelianCoset J),
      (∀ i, Set.range (c i).embedding.left ⊆ Z) ∧
      Z ∩ rationalPointSet J.toOver ⊆ ⋃ i, Set.range (c i).embedding.left

private theorem exists_infinite_maximal_component_of_closure
    {T I : Type*} [TopologicalSpace T] [Finite I] {S : Set T} {C : I → Set T}
    (hS : S.Infinite) (h : closure S = ⋃ i, C i)
    (hc : ∀ i, IsClosed (C i)) (hirr : ∀ i, IsIrreducible (C i)) :
    ∃ i, (S ∩ C i).Infinite ∧ closure (S ∩ C i) = C i := by
  let M := {i : I // Maximal (· ∈ Set.range C) (C i)}
  have heq : (⋃ i : M, C i.val) = ⋃ i, C i := by
    ext x
    constructor
    · simp only [Set.mem_iUnion]
      exact fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨U, hU, hmax⟩ := (Set.finite_range C).exists_le_maximal (Set.mem_range_self i)
      obtain ⟨j, rfl⟩ := hmax.1
      exact Set.mem_iUnion.mpr ⟨⟨j, hmax⟩, hU hi⟩
  have hh : ∀ i j : M, C i.val ⊆ C j.val → C j.val = C i.val :=
    fun i j hij ↦ (i.property.2 (Set.mem_range_self j.val) hij).antisymm hij
  obtain ⟨i, -, hi, hd⟩ := exists_infinite_component_of_closure hS (W := Set.univ)
    isClosed_univ (Set.subset_univ S) (h.trans heq.symm) (fun i : M ↦ hc i.val)
    (fun i : M ↦ hirr i.val) hh
  exact ⟨i.val, hi, hd⟩

/-- An infinite set of rational points in `J` has a closed abelian coset in its closure,
with positive dimension and Zariski-dense rational points, given the finite coset cover. -/
theorem exists_dense_positiveDimensional_coset {J : AbelianVariety K}
    (hML : MordellLangRationalCosetCover J) {S : Set J.toScheme}
    (hS : S ⊆ rationalPointSet J.toOver) (hinf : S.Infinite) :
    ∃ c : RationalAbelianCoset J, 0 < c.A.dim ∧ Dense (rationalPointSet c.A.toOver) ∧
      Set.range c.embedding.left ⊆ closure S := by
  obtain ⟨n, c, hc, hcover⟩ := hML (closure S) isClosed_closure
  let C (i : Fin n) := Set.range (c i).embedding.left
  have hclosed (i : Fin n) : IsClosed (C i) :=
    (c i).embedding.left.isClosedEmbedding.isClosed_range
  have hirr (i : Fin n) : IsIrreducible (C i) := by
    simpa only [C, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ ((c i).A.toScheme)).image (c i).embedding.left
        (c i).embedding.left.continuous.continuousOn
  have hdecomp : closure S = ⋃ i, C i := by
    apply Set.Subset.antisymm
    · apply closure_minimal (fun x hx ↦ hcover ⟨subset_closure hx, hS hx⟩)
      exact isClosed_iUnion_of_finite hclosed
    · exact Set.iUnion_subset hc
  obtain ⟨i, hi, hd⟩ :=
    exists_infinite_maximal_component_of_closure hinf hdecomp hclosed hirr
  refine ⟨c i, ?_, dense_rationalPointSet_of_closure_inter_range (c i).embedding hS hd, hc i⟩
  by_contra! hnonpos
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (c i).A.toScheme) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  have hzero : (c i).A.dim = 0 := hnonpos.antisymm Order.krullDim_nonneg
  let _ := (AbelianVariety.surjective_zeroSection_iff (c i).A).mpr hzero
  have : Finite (c i).A.toScheme := Finite.of_surjective _ (c i).A.zeroSection.surjective
  exact hi ((Set.finite_range (c i).embedding.left).inter_of_right _)

end CosetCover

section PicardTorsor

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsCurveOver K] [Smooth (X ↘ Spec (.of K))] [HasPicardScheme (X ↘ Spec (.of K))]

variable {d : ℕ} [HasPicardComponent (X ↘ Spec (.of K)) (d : ℤ)]

/-- The section of the actual degree component determined by a degree-`d` closed point. -/
def closedPointPicardDegreeSection (x : ClosedPointsOfDegree (k := K) (X := X) d) :
    𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ) :=
  (closedPointPicardSection_factors_degree x).choose

@[reassoc (attr := simp)]
theorem closedPointPicardDegreeSection_comp (x : ClosedPointsOfDegree (k := K) (X := X) d) :
    closedPointPicardDegreeSection x ≫ picardComponentι (X ↘ Spec (.of K)) (d : ℤ) = closedPointPicardSection x :=
  (closedPointPicardSection_factors_degree x).choose_spec

variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
  [HasPicardComponent (X ↘ Spec (.of K)) 0] [IsProper (picardComponent (X ↘ Spec (.of K)) 0).hom]
  [GeometricallyIntegral (picardComponent (X ↘ Spec (.of K)) 0).hom]

/-- Bundle the actual neutral Picard component with its canonical group law. -/
abbrev picardJacobian : AbelianVariety K where
  toOver := picardComponent (X ↘ Spec (.of K)) 0
  grpObj := inferInstance
  isProper := inferInstance
  geometricallyIntegral := inferInstance

/-- A rational degree-`d` class identifies the neutral and degree-`d` Picard components
by the actual torsor action. -/
def picardDegreeTranslation (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ)) :
    picardComponent (X ↘ Spec (.of K)) 0 ≅ picardComponent (X ↘ Spec (.of K)) (d : ℤ) := by
  have : IsIso (orbitMap (picardComponent (X ↘ Spec (.of K)) 0) a) := by
    rw [isIso_iff_yoneda_map_bijective]
    intro T
    let G := picardComponent (X ↘ Spec (.of K)) 0
    let ψ := ModObj.diffEquiv G (toUnit T ≫ a)
    change Function.Bijective (fun g : T ⟶ G ↦ g ≫ orbitMap G a)
    have h : (fun g : T ⟶ G ↦ g ≫ orbitMap G a) = ψ.symm := by
      funext g
      exact comp_orbitMap G g a
    rw [h]
    exact ψ.symm.bijective
  exact asIso (orbitMap (picardComponent (X ↘ Spec (.of K)) 0) a)

omit [Smooth (X ↘ Spec (.of K))] [HasPicardScheme (X ↘ Spec (.of K))]
  [IsProper (picardComponent (X ↘ Spec (.of K)) 0).hom]
  [GeometricallyIntegral (picardComponent (X ↘ Spec (.of K)) 0).hom] in
@[simp]
theorem picardDegreeTranslation_hom
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ)) :
    (picardDegreeTranslation a).hom = orbitMap (picardComponent (X ↘ Spec (.of K)) 0) a := rfl

omit [Smooth (X ↘ Spec (.of K))] [HasPicardScheme (X ↘ Spec (.of K))]
  [IsProper (picardComponent (X ↘ Spec (.of K)) 0).hom]
  [GeometricallyIntegral (picardComponent (X ↘ Spec (.of K)) 0).hom] in
private theorem picardDegreeTranslation_comp_leftTranslation
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ))
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) 0) :
    (leftTranslation b).hom ≫ (picardDegreeTranslation a).hom =
      orbitMap (picardComponent (X ↘ Spec (.of K)) 0) (b ≫ (picardDegreeTranslation a).hom) := by
  rw [picardDegreeTranslation_hom, comp_orbitMap, leftTranslation_hom, mul_comm,
    SemigroupAction.mul_smul]
  conv_rhs => rw [orbitMap, comp_orbitMap]
  simp only [ModObj.comp_smul, comp_toUnit_assoc]

/-- Lemma 4.1's positive-dimensional translate in the actual Picard torsor, deduced from
the finite-coset-cover form of Mordell–Lang for the curve's Jacobian. The closed subset `W`
can be the Abel image containing all the degree-`d` closed-point classes. -/
theorem exists_rational_abelian_translate_in_picard
    (hML : MordellLangRationalCosetCover (picardJacobian (X := X) (K := K)))
    (hd : d < gonality K X.functionField)
    (hinf : Infinite (ClosedPointsOfDegree (k := K) (X := X) d))
    {W : Set (picardScheme (X ↘ Spec (.of K))).left} (hW : IsClosed W)
    (hWcontains : Set.range (closedPointPicardPoint (k := K) (X := X) (d := d)) ⊆ W) :
    ∃ (A : AbelianVariety K) (i : A.toOver ⟶ picardComponent (X ↘ Spec (.of K)) 0)
      (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ)),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < A.dim ∧ Dense (rationalPointSet A.toOver) ∧
      Set.range ((i ≫ orbitMap (picardComponent (X ↘ Spec (.of K)) 0) a) ≫ picardComponentι (X ↘ Spec (.of K)) (d : ℤ)).left ⊆ W := by
  let _ := hinf
  let cl := IsLocalRing.closedPoint K
  let a₀ := closedPointPicardDegreeSection
    (Classical.choice (inferInstance : Nonempty (ClosedPointsOfDegree (k := K) (X := X) d)))
  let e := picardDegreeTranslation a₀
  let j := e.hom ≫ picardComponentι (X ↘ Spec (.of K)) (d : ℤ)
  let p (x : ClosedPointsOfDegree (k := K) (X := X) d) : (picardJacobian (X := X)).toScheme :=
    (closedPointPicardDegreeSection x ≫ e.inv).left cl
  have hp (x : ClosedPointsOfDegree (k := K) (X := X) d) :
      j.left (p x) = closedPointPicardPoint x := by
    change ((closedPointPicardDegreeSection x ≫ e.inv) ≫ e.hom ≫
      picardComponentι (X ↘ Spec (.of K)) (d : ℤ)).left cl = (closedPointPicardSection x).left cl
    simp [Category.assoc]
  have hpinj : Function.Injective p := by
    intro x y hxy
    apply closedPointPicardPoint_injective hd
    rw [← hp x, ← hp y, hxy]
  have hprat : Set.range p ⊆ rationalPointSet (picardJacobian (X := X)).toOver := by
    rintro _ ⟨x, rfl⟩
    exact ⟨closedPointPicardDegreeSection x ≫ e.inv, rfl⟩
  have hcl : closure (Set.range p) ⊆ j.left ⁻¹' W := by
    refine closure_minimal ?_ (hW.preimage j.left.continuous)
    rintro _ ⟨x, rfl⟩
    exact Set.mem_preimage.mpr (hp x ▸ hWcontains (Set.mem_range_self x))
  obtain ⟨c, hpos, hdense, hc⟩ :=
    exists_dense_positiveDimensional_coset hML hprat (Set.infinite_range_of_injective hpinj)
  refine ⟨c.A, c.inclusion, c.origin ≫ e.hom, c.isMonHom, c.isClosedImmersion, hpos, hdense, ?_⟩
  have hcomp : (c.embedding ≫ j).left =
      ((c.inclusion ≫ orbitMap (picardComponent (X ↘ Spec (.of K)) 0) (c.origin ≫ e.hom)) ≫
        picardComponentι (X ↘ Spec (.of K)) (d : ℤ)).left := by
    have h := picardDegreeTranslation_comp_leftTranslation a₀ c.origin
    simpa only [RationalAbelianCoset.embedding, j, Category.assoc] using
      congrArg (fun m : picardComponent (X ↘ Spec (.of K)) 0 ⟶
          picardComponent (X ↘ Spec (.of K)) (d : ℤ) ↦
        (c.inclusion ≫ m ≫ picardComponentι (X ↘ Spec (.of K)) (d : ℤ)).left) h
  rw [← hcomp]
  rintro _ ⟨x, rfl⟩
  exact (hcl (hc (Set.mem_range_self x)) : j.left (c.embedding.left x) ∈ W)

omit [Smooth (X ↘ Spec (.of K))] [HasPicardComponent (X ↘ Spec (.of K)) (d : ℤ)]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
  [HasPicardComponent (X ↘ Spec (.of K)) 0]
  [IsProper (picardComponent (X ↘ Spec (.of K)) 0).hom]
  [GeometricallyIntegral (picardComponent (X ↘ Spec (.of K)) 0).hom] in
/-- A morphism with reduced source and image in a closed Abel locus gives a unique divisor
in the represented divisor functor. -/
theorem existsUnique_effectiveDivisor_of_closedAbel_mem_range
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    {H T : Over (Spec (.of K))} [IsReduced T.left]
    (e : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of K)) d).toFunctor.RepresentableBy H)
    [IsClosedImmersion (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left]
    (φ : T ⟶ picardScheme (X ↘ Spec (.of K)))
    (hφ : Set.range φ.left ⊆ Set.range (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left) :
    ∃! D : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of K)) d).toFunctor.obj (op T),
      effectiveDivisorPicardClass (X ↘ Spec (.of K)) D =
        (picardSchemeRepresentableBy (X ↘ Spec (.of K))).homEquiv φ := by
  let β := effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e
  obtain ⟨D, _, _, _, hD⟩ := exists_finite_flat_divisor_of_abel_image
    (X ↘ Spec (.of K)) e φ hφ
  refine ⟨D, hD, fun E hE ↦ ?_⟩
  apply e.homEquiv.symm.injective
  apply Over.OverMorphism.ext
  apply (cancel_mono β.left).mp
  change ((e.homEquiv.symm E) ≫ β).left = ((e.homEquiv.symm D) ≫ β).left
  apply congrArg Over.Hom.left
  apply (picardSchemeRepresentableBy (X ↘ Spec (.of K))).homEquiv.injective
  change (picardSchemeRepresentableBy (X ↘ Spec (.of K))).homEquiv
    ((e.homEquiv.symm E) ≫ effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e) =
    (picardSchemeRepresentableBy (X ↘ Spec (.of K))).homEquiv
    ((e.homEquiv.symm D) ≫ effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e)
  rw [homEquiv_comp_effectiveDivisorAbelMorphism, homEquiv_comp_effectiveDivisorAbelMorphism,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, hE, hD]

/-- Lemma 4.1 with the closed Abel image as the effective locus. For a number field, the
arithmetic input is the rational finite-coset cover. Every rational point of the resulting
translate has a unique effective divisor, as does the whole translate as a divisor family. -/
theorem exists_rational_abelian_translate_with_unique_abel_lifts
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    (hML : MordellLangRationalCosetCover (picardJacobian (X := X) (K := K)))
    (hd : d < gonality K X.functionField)
    (hinf : Infinite (ClosedPointsOfDegree (k := K) (X := X) d))
    {H : Over (Spec (.of K))}
    (e : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of K)) d).toFunctor.RepresentableBy H)
    [IsClosedImmersion (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left]
    (hWcontains : Set.range (closedPointPicardPoint (k := K) (X := X) (d := d)) ⊆
      Set.range (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left) :
    ∃ (A : AbelianVariety K) (i : A.toOver ⟶ picardComponent (X ↘ Spec (.of K)) 0)
      (a : 𝟙_ (Over (Spec (.of K))) ⟶ picardComponent (X ↘ Spec (.of K)) (d : ℤ)),
      let α := i ≫ orbitMap (picardComponent (X ↘ Spec (.of K)) 0) a ≫
        picardComponentι (X ↘ Spec (.of K)) (d : ℤ)
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < A.dim ∧ Dense (rationalPointSet A.toOver) ∧
      Set.range α.left ⊆ Set.range (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left ∧
      ∀ (T : Over (Spec (.of K))) [IsReduced T.left] (y : T ⟶ A.toOver),
        ∃! D : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of K)) d).toFunctor.obj (op T),
          effectiveDivisorPicardClass (X ↘ Spec (.of K)) D =
            (picardSchemeRepresentableBy (X ↘ Spec (.of K))).homEquiv (y ≫ α) := by
  have hW := (effectiveDivisorAbelMorphism (X ↘ Spec (.of K)) e).left.isClosedEmbedding.isClosed_range
  obtain ⟨A, i, a, hi₁, hi₂, hpos, hdense, hα⟩ :=
    exists_rational_abelian_translate_in_picard hML hd hinf hW hWcontains
  rw [Category.assoc] at hα
  refine ⟨A, i, a, hi₁, hi₂, hpos, hdense, hα, fun T _ y ↦ ?_⟩
  refine existsUnique_effectiveDivisor_of_closedAbel_mem_range e _ ?_
  rintro _ ⟨t, rfl⟩
  exact hα ⟨y.left t, rfl⟩

end PicardTorsor

#print axioms exists_dense_positiveDimensional_coset
#print axioms closedPointPicardDegreeSection_comp
#print axioms picardDegreeTranslation_hom
#print axioms exists_rational_abelian_translate_in_picard
#print axioms exists_rational_abelian_translate_with_unique_abel_lifts

end

end GonalityDensity
