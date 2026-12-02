import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import DensityHorizontalComponents
import DensityGaloisComponents
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-! # Reduced horizontal subschemes of a finite flat divisor family -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

set_option linter.style.haveILetI false

universe u

private def sectionsDegreeOverField {k : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec k) : ℕ :=
  letI := ((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom.toAlgebra
  Module.finrank k Γ(X, ⊤)

/-- The degree of the fibre at `a`, defined as its length over the residue field.
This definition can also be used when the morphism is only generically flat. -/
def finiteFibreDegree {T A : Scheme.{u}} (f : T ⟶ A) (a : A) : ℕ :=
  sectionsDegreeOverField (pullback.snd f (A.fromSpecResidueField a))

private theorem degree_over_field {k : CommRingCat.{u}} {X : Scheme.{u}}
    (hk : IsField k) (f : X ⟶ Spec k) [IsFinite f] [Flat f] (x : Spec k) :
    f.finrank x = sectionsDegreeOverField f := by
  letI : Field k := hk.toField
  letI : IsAffine X := isAffine_of_isAffineHom f
  let φ : k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso k).inv ≫ f.appTop
  have hf : f = X.isoSpec.hom ≫ Spec.map φ := by
    simp only [Scheme.isoSpec, asIso_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← SpecMap_ΓSpecIso_hom, φ]
    simp
  have hIso : Spec.map φ = X.isoSpec.inv ≫ f := by simp [hf]
  letI : IsFinite (Spec.map φ) := hIso ▸ (inferInstance : IsFinite (X.isoSpec.inv ≫ f))
  letI : Flat (Spec.map φ) := hIso ▸ (inferInstance : Flat (X.isoSpec.inv ≫ f))
  have hFin : φ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff]
    infer_instance
  have hFlat : φ.hom.Flat := by
    rw [← Flat.SpecMap_iff]
    infer_instance
  conv_lhs => rw [hf, Scheme.Hom.finrank_comp_left_of_isIso,
    Scheme.Hom.finrank_SpecMap_eq_finrank hFin hFlat]
  letI : Algebra k Γ(X, ⊤) := φ.hom.toAlgebra
  change φ.hom.finrank _ = @Module.finrank k Γ(X, ⊤) _ _ φ.hom.toAlgebra.toModule
  rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.finrank_algebraMap]
  exact congrFun Module.rankAtStalk_eq_finrank_of_free _

/-- The fibre degree agrees with the flat rank. -/
theorem finiteFibreDegree_eq_finrank {T A : Scheme.{u}} (f : T ⟶ A)
    [IsFinite f] [Flat f] (a : A) : finiteFibreDegree f a = f.finrank a := by
  change sectionsDegreeOverField (pullback.snd f (A.fromSpecResidueField a)) = _
  let x : Spec (A.residueField a) := default
  have h := degree_over_field (k := A.residueField a) (Semifield.toIsField _)
    (pullback.snd f (A.fromSpecResidueField a)) x
  rw [Scheme.Hom.finrank_pullback_snd, Scheme.fromSpecResidueField_apply] at h
  exact h.symm

private theorem sectionsDegreeOverField_pos {k : CommRingCat.{u}} {X : Scheme.{u}}
    (hk : IsField k) (f : X ⟶ Spec k) [IsFinite f] [Nonempty X] :
    0 < sectionsDegreeOverField f := by
  letI : Field k := hk.toField
  letI : IsAffine X := isAffine_of_isAffineHom f
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom.toAlgebra
  have hfin : (((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom).Finite := by
    apply RingHom.Finite.comp f.finite_appTop
    exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso k).inv).surjective
  letI : Module.Finite k Γ(X, ⊤) := hfin
  apply Module.finrank_pos_iff.mpr
  by_contra! h
  have he := PrimeSpectrum.isEmpty_iff_subsingleton.mpr h
  let x : X := Classical.choice ‹Nonempty X›
  exact he.false (X.isoSpec.hom x)

/-- A finite surjective morphism has strictly positive fibre degree at every point. -/
theorem finiteFibreDegree_pos_of_surjective {T A : Scheme.{u}} (f : T ⟶ A) [IsFinite f]
    (hf : Function.Surjective f) (a : A) : 0 < finiteFibreDegree f a := by
  let g := A.fromSpecResidueField a
  let b : Spec (A.residueField a) := default
  obtain ⟨x, hx⟩ := hf a
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x b
    (hx.trans (A.fromSpecResidueField_apply a b).symm)
  letI : Nonempty ↥(pullback f g) := ⟨z⟩
  exact sectionsDegreeOverField_pos (k := A.residueField a) (Semifield.toIsField _)
    (pullback.snd f g)

private theorem degree_over_field_mono {k : CommRingCat.{u}} {X T : Scheme.{u}}
    (hk : IsField k) (f : T ⟶ Spec k) (i : X ⟶ T) [IsFinite f] [IsClosedImmersion i] :
    sectionsDegreeOverField (i ≫ f) ≤ sectionsDegreeOverField f := by
  letI : Field k := hk.toField
  letI : IsAffine T := isAffine_of_isAffineHom f
  letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom.toAlgebra
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso k).inv ≫ (i ≫ f).appTop).hom.toAlgebra
  have hfin : (((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom).Finite := by
    apply RingHom.Finite.comp f.finite_appTop
    exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso k).inv).surjective
  letI : Module.Finite k Γ(T, ⊤) := hfin
  let φ : Γ(T, ⊤) →ₐ[k] Γ(X, ⊤) :=
    { i.appTop.hom with
      commutes' := fun c ↦ by
        change i.appTop (((Scheme.ΓSpecIso k).inv ≫ f.appTop) c) =
          ((Scheme.ΓSpecIso k).inv ≫ (i ≫ f).appTop) c
        rw [Scheme.Hom.comp_appTop, ← Category.assoc]
        rfl }
  exact LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap)
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2

/-- A closed subscheme of a finite scheme over a base has no larger fibre degree. -/
theorem finiteFibreDegree_comp_le {X T A : Scheme.{u}} (f : T ⟶ A) (i : X ⟶ T)
    [IsFinite f] [IsClosedImmersion i] (a : A) :
    finiteFibreDegree (i ≫ f) a ≤ finiteFibreDegree f a := by
  let g := A.fromSpecResidueField a
  let e := pullbackRightPullbackFstIso f g i
  let j := e.inv ≫ pullback.snd i (pullback.fst f g)
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion
    (e.inv ≫ pullback.snd i (pullback.fst f g)))
  have hj : j ≫ pullback.snd f g = pullback.snd (i ≫ f) g := by simp [j, e]
  have h := degree_over_field_mono (k := A.residueField a) (Semifield.toIsField _)
    (pullback.snd f g) j
  rw [hj] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- If an irreducible component dominates `C`, its reduced induced scheme
is integral and still maps onto `C`. For a finite flat family over an
irreducible scheme `A` it also maps finitely and surjectively onto `A`,
with fibre degree at most the rank of the original family. -/
theorem exists_reduced_horizontal_subscheme {T C A : Scheme.{u}} [IrreducibleSpace A]
    (p : T ⟶ C) (f : T ⟶ A) [IsFinite f] [Flat f]
    {Z : Set T} (hZ : Z ∈ irreducibleComponents T) (hp : p '' Z = Set.univ) :
    ∃ (X : Scheme.{u}) (i : X ⟶ T), IsIntegral X ∧ IsClosedImmersion i ∧ Set.range i = Z ∧
      Function.Surjective (i ≫ p) ∧ IsFinite (i ≫ f) ∧ Function.Surjective (i ≫ f) ∧
      ∀ a, finiteFibreDegree (i ≫ f) a ≤ f.finrank a := by
  let Y : Closeds T := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Y
  let i := I.subschemeι
  letI : IsIntegral I.subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZ.1
  have hi : Set.range i = Z := by
    rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let η := genericPoints.ofComponent ⟨Z, hZ⟩
  have hη : f η.val = genericPoint A := by
    have h := f.isMaximallyDominating_of_flat η.property
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at h
  have hmem : η.val ∈ Set.range i := by
    rw [hi]
    exact (genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).mem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨I.subscheme, i, inferInstance, inferInstance, hi, ?_, inferInstance, ?_, ?_⟩
  · rw [← Set.range_eq_univ]
    change Set.range (p ∘ i) = Set.univ
    rw [Set.range_comp, hi, hp]
  · rw [← Set.range_eq_univ]
    apply Set.eq_univ_of_forall
    intro a
    have hclosed := (i ≫ f).isClosedMap _ isClosed_univ
    rw [Set.image_univ] at hclosed
    apply (genericPoint_specializes a).mem_closed hclosed
    exact ⟨x, by rw [Scheme.Hom.comp_apply, hx, hη]⟩
  · intro a
    exact (finiteFibreDegree_comp_le f i a).trans_eq (finiteFibreDegree_eq_finrank f a)

/-- An infinite family of effective fibres supplies a reduced integral horizontal
subscheme of the total divisor, with positive fibre degree bounded by the rank
of the original finite flat family. -/
theorem exists_bounded_horizontal_subscheme_of_divisor_fibres {k : Type u} [Field k]
    {T C A : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [NoetherianSpace T] [IrreducibleSpace A]
    (p : T ⟶ C) [IsProper p] (f : T ⟶ A) [IsFinite f] [Flat f]
    {ι : Type*} (E : ι → SchemeWeilDivisor C) (d : ℕ)
    (hE : (Set.range E).Infinite) (heff : ∀ i, 0 ≤ E i)
    (hdeg : ∀ i, SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) (E i) ≤ d)
    (hsupp : ∀ i (x : CodimensionOnePoint C), x ∈ (E i).support → x.val ∈ Set.range p)
    (hrank : ∀ a, f.finrank a = d) :
    ∃ (X : Scheme.{u}) (i : X ⟶ T), IsIntegral X ∧ IsClosedImmersion i ∧
      Function.Surjective (i ≫ p) ∧ IsFinite (i ≫ f) ∧ Function.Surjective (i ≫ f) ∧
      ∀ a, 0 < finiteFibreDegree (i ≫ f) a ∧ finiteFibreDegree (i ≫ f) a ≤ d := by
  obtain ⟨Z, hZ, hp⟩ := exists_horizontal_component_of_divisor_fibres p E d hE heff hdeg hsupp
  obtain ⟨X, i, hX, hi, _, hp', hf, hf', hdeg'⟩ := exists_reduced_horizontal_subscheme p f hZ hp
  exact ⟨X, i, hX, hi, hp', hf, hf', fun a ↦
    ⟨finiteFibreDegree_pos_of_surjective (i ≫ f) hf' a, (hdeg' a).trans_eq (hrank a)⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a perfect field, the bounded horizontal subscheme can be chosen over
the ground field so that its geometric base change is reduced, its components
form one Galois orbit, and every geometric component still dominates the curve. -/
theorem exists_geometrically_horizontal_subscheme_of_divisor_fibres {k : Type u}
    [Field k] [PerfectField k] {T C A : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [NoetherianSpace T] [IrreducibleSpace A]
    (p : T ⟶ C) [IsProper p] (f : T ⟶ A) [IsFinite f] [Flat f]
    [IrreducibleSpace ↥(pullback (C ↘ Spec (.of k)) (Spec.algebraMap k (AlgebraicClosure k)))]
    {ι : Type*} (E : ι → SchemeWeilDivisor C) (d : ℕ)
    (hE : (Set.range E).Infinite) (heff : ∀ i, 0 ≤ E i)
    (hdeg : ∀ i, SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) (E i) ≤ d)
    (hsupp : ∀ i (x : CodimensionOnePoint C), x ∈ (E i).support → x.val ∈ Set.range p)
    (hrank : ∀ a, f.finrank a = d) :
    ∃ (X : Scheme.{u}) (i : X ⟶ T),
      let q := C ↘ Spec (.of k)
      let s := Spec.algebraMap k (AlgebraicClosure k)
      let g := (i ≫ p) ≫ q
      let P := pullback g s
      let π : P ⟶ pullback q s :=
        pullback.map g s q s (i ≫ p) (𝟙 _) (𝟙 _) (by simp [g]) (by simp)
      IsIntegral X ∧ IsClosedImmersion i ∧
      IsFinite (i ≫ f) ∧ Function.Surjective (i ≫ f) ∧
      (∀ a, 0 < finiteFibreDegree (i ≫ f) a ∧ finiteFibreDegree (i ≫ f) a ≤ d) ∧
      IsReduced P ∧
      (∀ U V : irreducibleComponents ↥P, ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
        galoisOnBaseChange g σ '' U.val = V.val) ∧
      ∀ U : irreducibleComponents ↥P, π '' U.val = Set.univ := by
  obtain ⟨X, i, hX, hi, hp, hf, hs, hdegree⟩ :=
    exists_bounded_horizontal_subscheme_of_divisor_fibres p f E d hE heff hdeg hsupp hrank
  have : IsGalois k (AlgebraicClosure k) := ⟨⟩
  let q := C ↘ Spec (.of k)
  let g := (i ≫ p) ≫ q
  have : IsProper g := inferInstanceAs (IsProper ((i ≫ p) ≫ q))
  refine ⟨X, i, hX, hi, hf, hs, hdegree, inferInstance, ?_, ?_⟩
  · intro U V
    exact exists_geometric_component_conjugacy g U.property V.property
  · intro U
    exact image_geometric_component_eq_univ g q (i ≫ p) rfl hp U.property

#print axioms finiteFibreDegree_eq_finrank
#print axioms finiteFibreDegree_comp_le
#print axioms exists_reduced_horizontal_subscheme
#print axioms exists_bounded_horizontal_subscheme_of_divisor_fibres
#print axioms exists_geometrically_horizontal_subscheme_of_divisor_fibres

end
end GonalityDensity
