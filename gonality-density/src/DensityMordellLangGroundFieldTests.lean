import DensityMordellLangArithmetic
import DensityMordellLangStabilizer

/-!
# Ground-field test points for the geometric stabilizer

For a closed arithmetic variety with dense ground-field rational points,
the geometric translation stabilizer can be determined by finitely many
ground-field points. The translation being tested may be geometric.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u v

noncomputable section

/-- A dense family of sections in a closed subset contains a finite subfamily
that tests every rational translation against the stabilizer. -/
theorem exists_finite_translationStabilizer_tests_of_dense_sections
    {k : Type u} [Field k] (J : AbelianVariety k)
    (Z : Set J.toScheme) (hZ : IsClosed Z) {I : Type v}
    (s : I → (𝟙_ (Over (Spec (.of k))) ⟶ J.toOver))
    (hS : closure (Set.range (evaluateSection ∘ s)) = Z) :
    ∃ F : Finset I, ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ J.toOver,
      (∀ i ∈ F, evaluateSection (a * s i) ∈ Z) ↔ a ∈ rationalTranslationStabilizer J Z := by
  classical
  have hPoints (i : I) : evaluateSection (s i) ∈ Z :=
    hS ▸ subset_closure (Set.mem_range_self i)
  have hDense : closure (Z ∩ rationalPointSet J.toOver) = Z := by
    refine (closure_minimal Set.inter_subset_left hZ).antisymm ?_
    nth_rw 1 [← hS]
    apply closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨hPoints i, s i, rfl⟩
  obtain ⟨F₀, hF₀⟩ := exists_finite_rational_translation_stabilizer_tests J Z hZ hDense
  have : IsNoetherian J.toScheme := ⟨⟩
  let U (i : I) : Set J.toScheme := ((leftTranslation (s i)).hom.left ⁻¹' Z)ᶜ
  have hOpen (i : I) : IsOpen (U i) :=
    (hZ.preimage (leftTranslation (s i)).hom.left.continuous).isOpen_compl
  obtain ⟨F, hF⟩ := (TopologicalSpace.NoetherianSpace.isCompact (⋃ i, U i)).elim_finite_subcover
    U hOpen Set.Subset.rfl
  refine ⟨F, fun a ↦ ?_⟩
  have he (c : 𝟙_ (Over (Spec (.of k))) ⟶ J.toOver) :
      (leftTranslation c).hom.left (evaluateSection a) =
        (leftTranslation a).hom.left (evaluateSection c) := by
    rw [← evaluateSection_comp, ← evaluateSection_comp]
    simp [mul_comm]
  constructor
  · intro ha
    have hAll (i : I) : evaluateSection (a * s i) ∈ Z := by
      by_contra h
      have hai : evaluateSection a ∈ U i := by
        change (leftTranslation (s i)).hom.left (evaluateSection a) ∉ Z
        simpa [he (s i), ← evaluateSection_comp] using h
      obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_iUnion.mpr ⟨i, hai⟩))
      apply hj'
      change (leftTranslation (s j)).hom.left (evaluateSection a) ∈ Z
      simpa [he (s j), ← evaluateSection_comp] using ha j hj
    have hSubset : Z ⊆ (leftTranslation a).hom.left ⁻¹' Z := by
      nth_rw 1 [← hS]
      apply closure_minimal _ (hZ.preimage (leftTranslation a).hom.left.continuous)
      rintro _ ⟨i, rfl⟩
      change (leftTranslation a).hom.left (evaluateSection (s i)) ∈ Z
      simpa [← evaluateSection_comp] using hAll i
    apply (hF₀ a).mp
    intro z _
    have hz := hSubset z.property
    change (leftTranslation a).hom.left (evaluateSection z.val) ∈ Z at hz
    simpa [← evaluateSection_comp] using hz
  · intro ha i _
    have ha' : rationalTranslate J a Z = Z := ha
    have hm : evaluateSection (a * s i) ∈ rationalTranslate J a Z := by
      refine ⟨evaluateSection (s i), hPoints i, ?_⟩
      simp [← evaluateSection_comp]
    exact ha' ▸ hm

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

local notation "Bk" => Spec (CommRingCat.of k)
local notation "Bl" => Spec (CommRingCat.of L)
local notation "Uk" => 𝟙_ (Over Bk)
local notation "Ul" => 𝟙_ (Over Bl)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a rational section using the cartesian pullback of the abelian variety. -/
def abelianSectionBaseChange (J : AbelianVariety k) (s : Uk ⟶ J.toOver) :
    Ul ⟶ (J.baseChange L).toOver :=
  Over.homMk (pullback.lift (Spec.algebraMap k L ≫ s.left) (𝟙 _) (by simp [Over.tensorUnit_hom]))
    (by
      change _ ≫ pullback.snd J.toOver.hom (Spec.algebraMap k L) = 𝟙 Bl
      exact pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Projection of the extended section recovers the original rational point. -/
theorem evaluateSection_abelianSectionBaseChange (J : AbelianVariety k)
    (s : Uk ⟶ J.toOver) :
    abelianBaseChangeProjection (L := L) J (evaluateSection (abelianSectionBaseChange J s)) =
      evaluateSection s := by
  change (pullback.lift (Spec.algebraMap k L ≫ s.left) (𝟙 _) _ ≫ pullback.fst _ _)
      (IsLocalRing.closedPoint L) = s.left (IsLocalRing.closedPoint k)
  rw [pullback.lift_fst, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

private theorem range_abelianSectionBaseChange_eq_extendedRationalPointSet
    (J : AbelianVariety k) (Z : Set J.toScheme) :
    Set.range (fun z : {s : Uk ⟶ J.toOver // evaluateSection s ∈ Z} ↦
      evaluateSection (abelianSectionBaseChange (L := L) J z.val)) =
      extendedRationalPointSet (L := L) J Z := by
  rw [extendedRationalPointSet_eq_preimage]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    change abelianBaseChangeProjection (L := L) J
      (evaluateSection (abelianSectionBaseChange J s.val)) ∈ Z ∩ rationalPointSet J.toOver
    rw [evaluateSection_abelianSectionBaseChange]
    exact ⟨s.property, s.val, rfl⟩
  · rintro ⟨hy, s, hs⟩
    let t := Spec.algebraMap k L
    let F := Over.pullback t
    let π := abelianBaseChangeProjection (L := L) J
    let u := evaluateSection (abelianSectionBaseChange (L := L) J s)
    have hπu : π u = evaluateSection s := evaluateSection_abelianSectionBaseChange J s
    have hπy : π y = evaluateSection s := hs.symm
    have hRange : Set.range (F.map s).left = π ⁻¹' Set.range s.left :=
      Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left _ s)
    have hu : u ∈ Set.range (F.map s).left := by
      rw [hRange]
      exact ⟨IsLocalRing.closedPoint k, hπu.symm⟩
    have hy' : y ∈ Set.range (F.map s).left := by
      rw [hRange]
      exact ⟨IsLocalRing.closedPoint k, hπy.symm⟩
    have : Subsingleton (Ul).left := by
      rw [Over.tensorUnit_left]
      infer_instance
    let ε := Functor.LaxMonoidal.ε F
    have : IsIso ε := inferInstance
    let e : (Ul).left ≅ (F.obj Uk).left := (Over.forget Bl).mapIso (asIso ε)
    have : Subsingleton (F.obj Uk).left := e.inv.homeomorph.subsingleton
    obtain ⟨s₀, hs₀⟩ := hu
    obtain ⟨s₁, hs₁⟩ := hy'
    have he : u = y := by rw [← hs₀, ← hs₁, Subsingleton.elim s₀ s₁]
    refine ⟨⟨s, ?_⟩, he⟩
    rw [← hπy]
    exact hy

/-- The geometric stabilizer of a rationally dense arithmetic closed subset
can be tested on a finite tuple of ground-field rational points. -/
theorem exists_finite_geometric_stabilizer_tests_ground_points
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hDense : closure (Z ∩ rationalPointSet J.toOver) = Z) :
    ∃ F : Finset {s : Uk ⟶ J.toOver // evaluateSection s ∈ Z},
      let ZL := abelianBaseChangeProjection (L := L) J ⁻¹' Z
      ∀ a : Ul ⟶ (J.baseChange L).toOver,
        (∀ z ∈ F, evaluateSection (a * abelianSectionBaseChange J z.val) ∈ ZL) ↔
          a ∈ rationalTranslationStabilizer (J.baseChange L) ZL := by
  let π := abelianBaseChangeProjection (L := L) J
  let ZL := π ⁻¹' Z
  let s (z : {s : Uk ⟶ J.toOver // evaluateSection s ∈ Z}) :=
    abelianSectionBaseChange (L := L) J z.val
  have hLClosed : IsClosed ZL := hZ.preimage π.continuous
  have hRange : Set.range (evaluateSection ∘ s) = extendedRationalPointSet (L := L) J Z :=
    range_abelianSectionBaseChange_eq_extendedRationalPointSet (L := L) J Z
  have hLDense : closure (Set.range (evaluateSection ∘ s)) = ZL := by
    calc
      _ = closure (extendedRationalPointSet (L := L) J Z) := congrArg closure hRange
      _ = π ⁻¹' closure (Z ∩ rationalPointSet J.toOver) :=
        closure_extendedRationalPointSet (L := L) J Z
      _ = ZL := congrArg (fun W : Set J.toScheme ↦ π ⁻¹' W) hDense
  exact exists_finite_translationStabilizer_tests_of_dense_sections (J.baseChange L)
    ZL hLClosed s hLDense

end
end GonalityDensity

#print axioms GonalityDensity.exists_finite_translationStabilizer_tests_of_dense_sections
#print axioms GonalityDensity.exists_finite_geometric_stabilizer_tests_ground_points
