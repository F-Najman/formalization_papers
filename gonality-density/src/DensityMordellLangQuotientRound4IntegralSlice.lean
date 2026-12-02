import DensityMordellLangQuotientRound4SliceNearUnit
import DensityMordellLangQuotientRound4SliceSpreading
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# An integral affine transverse slice
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false in
theorem cosetSliceAction_comp {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    {C J T T' : D} [GrpObj J] (i : C ⟶ J) (t : T ⟶ J) (j : T' ⟶ T) :
    cosetSliceAction i (j ≫ t) = (𝟙 C ⊗ₘ j) ≫ cosetSliceAction i t := by
  simp only [cosetSliceAction, MonObj.comp_mul, tensorHom_fst_assoc, Category.id_comp]
  rw [← Category.assoc _ (snd C T), tensorHom_snd]
  simp only [Category.assoc]

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => Spec (CommRingCat.of k)

omit [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_integralAffineOpen_of_smooth {X : Scheme.{u}}
    (f : X ⟶ B) [Smooth f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral U.toScheme := by
  have hReg (y : X) : IsRegularLocalRing (X.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f y
  have hDomain (y : X) : IsDomain (X.presheaf.stalk y) := by
    have := hReg y
    exact TauCeti.IsRegularLocalRing.isDomain
  have hMin (y : X) : Unique (minimalPrimes (X.presheaf.stalk y)) := by
    have := hDomain y
    infer_instance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hMin x
  obtain ⟨c, hc, -⟩ := existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk x
  let W : X.Opens := ⟨c.val, isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk hMin c.property⟩
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W from hc)
  have hIrr : IsIrreducible (U : Set X) := ⟨⟨x, hxU⟩,
    c.property.1.2.open_subset U.isOpen hUW⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIrr
  have : IsReduced X := isReduced_of_isReduced_stalk X
  exact ⟨U, hxU, hU, isIntegral_of_irreducibleSpace_of_isReduced U.toScheme⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth closed abelian subgroup in characteristic zero has an affine
integral slice on which its full translation action is étale. -/
theorem exists_affine_integral_etale_slice {J C : AbelianVariety k}
    (i : C.toOver ⟶ J.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (T : Over B) (t : T ⟶ J.toOver), IsAffine T.left ∧ IsIntegral T.left ∧
      LocallyOfFiniteType T.hom ∧ Etale (cosetSliceAction i t).left := by
  obtain ⟨T, t, s, z, _, hFt, _, W, hW, hEt⟩ := exists_affine_slice_etale_near_unit i
  let H := C.toOver
  let e : T ⟶ H ⊗ T := cosetSliceUnit
  have hs : s ≫ e = lift η[H] s := by
    have h₁ : (1 : (𝟙_ (Over B)) ⟶ H) = η[H] := by
      rw [CategoryTheory.Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · change s ≫ lift (1 : T ⟶ H) (𝟙 T) ≫ fst H T = lift η[H] s ≫ fst H T
      rw [lift_fst, lift_fst, MonObj.comp_one, h₁]
    · change s ≫ lift (1 : T ⟶ H) (𝟙 T) ≫ snd H T = lift η[H] s ≫ snd H T
      rw [lift_snd, lift_snd, Category.comp_id]
  let U := e.left ⁻¹ᵁ W
  have hxU : s.left z ∈ U := by
    change e.left (s.left z) ∈ W
    have he := congrArg (fun f : (𝟙_ (Over B)) ⟶ H ⊗ T ↦ f.left z) hs
    exact he.symm ▸ hW
  let T₁ := Over.mk (U.ι ≫ T.hom)
  let j : T₁ ⟶ T := Over.homMk U.ι rfl
  let t₁ := j ≫ t
  let e₁ : T₁ ⟶ H ⊗ T₁ := cosetSliceUnit
  let m := 𝟙 H ⊗ₘ j
  have hT₁ : LocallyOfFiniteType T₁.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ T.hom))
  have hOpen : IsOpenImmersion m.left := morphismProperty_tensorHom_left @IsOpenImmersion _ _
    (by change IsOpenImmersion (𝟙 H.left); infer_instance)
    (show IsOpenImmersion U.ι from inferInstance)
  have he₁ : e₁ ≫ m = j ≫ e := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e₁, m, e, cosetSliceUnit, MonObj.comp_one]
    · simp [e₁, m, e, cosetSliceUnit]
  let a := cosetSliceAction i t
  let a₁ := cosetSliceAction i t₁
  have ha₁ : a₁.left = m.left ≫ a.left := congrArg Over.Hom.left (cosetSliceAction_comp i t j)
  have hÉtale : Etale a₁.left := by
    apply etale_cosetSliceAction_of_etale_at_unitSection i t₁
    intro y
    refine ⟨m.left ⁻¹ᵁ W, ?_, ?_⟩
    · change m.left (e₁.left y) ∈ W
      have hPoint : m.left (e₁.left y) = e.left (j.left y) :=
        congrArg (fun f : T₁ ⟶ H ⊗ T ↦ f.left y) he₁
      exact hPoint.symm ▸ (show e.left (j.left y) ∈ W from y.property)
    · rw [ha₁, ← Category.assoc, ← morphismRestrict_ι]
      rw [Category.assoc]
      infer_instance
  let p := snd H T₁
  have hpFlat : Flat p.left := inferInstanceAs (Flat (pullback.snd H.hom T₁.hom))
  have hpSurj : Surjective p.left := by
    constructor
    intro y
    refine ⟨e₁.left y, ?_⟩
    exact congrArg (fun f : T₁ ⟶ T₁ ↦ f.left y) (lift_snd (1 : T₁ ⟶ H) (𝟙 T₁))
  have hSmooth : Smooth (p.left ≫ T₁.hom) := by
    rw [p.w, ← a₁.w]
    infer_instance
  have hT₁Smooth : Smooth T₁.hom := Smooth.of_comp_surjective p.left T₁.hom
  obtain ⟨V, _, hV, hIntegral⟩ := exists_integralAffineOpen_of_smooth T₁.hom ⟨s.left z, hxU⟩
  let T₂ := Over.mk (V.ι ≫ T₁.hom)
  let j₂ : T₂ ⟶ T₁ := Over.homMk V.ι rfl
  have hOpen₂ : IsOpenImmersion (𝟙 H ⊗ₘ j₂).left :=
    morphismProperty_tensorHom_left @IsOpenImmersion _ _
      (by change IsOpenImmersion (𝟙 H.left); infer_instance)
      (show IsOpenImmersion V.ι from inferInstance)
  refine ⟨T₂, j₂ ≫ t₁, hV, hIntegral, inferInstanceAs (LocallyOfFiniteType (V.ι ≫ T₁.hom)), ?_⟩
  rw [cosetSliceAction_comp i t₁ j₂, Over.comp_left]
  infer_instance

#print axioms exists_affine_integral_etale_slice

end
end GonalityDensity
