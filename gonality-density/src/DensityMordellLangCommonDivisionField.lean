import DensityMordellLangDivisionUnramified
import DensityMordellLangBoundedUnramifiedFields
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # A common finite Galois division field from good reduction -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField

namespace GonalityDensity

universe u

noncomputable section

variable {k Ω : Type u} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]

local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
omit [NumberField k] in
private theorem exists_divisionPoint_of_divisionFibrePoint
    {F : Type u} [Field F] [Algebra k F] (A : AbelianVariety k) (n : ℕ)
    (P : U ⟶ A.toOver) (t : Spec (CommRingCat.of F) ⟶ abelianDivisionFibre A.toOver n P)
    (ht : t ≫ abelianDivisionFibreStructure A.toOver n P = Spec.algebraMap k F) :
    ∃ q : Over.mk (Spec.algebraMap k F) ⟶ A.toOver,
      q.left = t ≫ abelianDivisionFibrePoint A.toOver n P ∧ q ^ n = toUnit _ ≫ P := by
  let i := abelianDivisionFibrePoint A.toOver n P
  let g := abelianDivisionFibreStructure A.toOver n P
  have hi : i ≫ A.toOver.hom = g := by
    change pullback.fst ((𝟙 A.toOver) ^ n).left P.left ≫ A.toOver.hom =
      pullback.snd ((𝟙 A.toOver) ^ n).left P.left
    rw [← Over.w ((𝟙 A.toOver) ^ n), ← Category.assoc, pullback.condition, Category.assoc, Over.w P]
    exact Category.comp_id _
  let q : Over.mk (Spec.algebraMap k F) ⟶ A.toOver :=
    Over.homMk (t ≫ i) (by rw [Category.assoc, hi, ht]; rfl)
  refine ⟨q, rfl, Over.OverMorphism.ext ?_⟩
  change (q ^ n).left = Spec.algebraMap k F ≫ P.left
  have hq : q.left ≫ ((𝟙 A.toOver) ^ n).left = Spec.algebraMap k F ≫ P.left := by
    change (t ≫ i) ≫ ((𝟙 A.toOver) ^ n).left = _
    rw [Category.assoc, show i ≫ ((𝟙 A.toOver) ^ n).left = g ≫ P.left
      from pullback.condition, ← Category.assoc, ht]
  rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id] at hq
  exact hq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If an abelian variety has good reduction outside a fixed finite set, and (n) is
invertible at every place outside that set, all rational points are divisible by (n)
in a single finite Galois extension. -/
theorem exists_uniform_abelian_division_field
    (A : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : k))
    (S : Set (HeightOneSpectrum (𝓞 k))) (hS : S.Finite)
    (hModel : ∀ v ∉ S, Nonempty (AbelianDvrGroupModel A v))
    (hUnit : ∀ v ∉ S, IsUnit (n : Localization.AtPrime v.asIdeal)) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ IsGalois k L ∧
      ∀ P : U ⟶ A.toOver, ∃ q : Over.mk (Spec.algebraMap k L) ⟶ A.toOver,
        q ^ n = toUnit _ ≫ P := by
  obtain ⟨b, hb⟩ := exists_abelianDivisionFibre_residueDegree_bound A.toOver n hn
  obtain ⟨L, hL, hGal, hContains⟩ :=
    exists_common_galois_field_of_bounded_unramifiedness (Ω := Ω) S hS b
  refine ⟨L, hL, hGal, fun P ↦ ?_⟩
  let i := abelianDivisionFibrePoint A.toOver n P
  let g := abelianDivisionFibreStructure A.toOver n P
  obtain ⟨hgFin, _⟩ := finite_etale_abelianDivisionFibre A.toOver n hn P
  have hg : IsFinite g := hgFin
  have hMult : Surjective ((𝟙 A.toOver) ^ n).left := surjective_npow_abelianVariety A n hn
  have hSurj : Surjective g :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback ((𝟙 A.toOver) ^ n).left P.left) hMult
  obtain ⟨x, _⟩ := g.surjective (IsLocalRing.closedPoint k)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨t, ht, _⟩ := g.exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := Ω) x
  let F := geometricPointField (k := k) t
  obtain ⟨hDeg, s, hs, _⟩ := geometricPointField_lifts g t ht
  have hF : FiniteDimensional k F := by
    apply Module.finite_of_finrank_pos
    rw [← hDeg]
    exact (g.residueDegree_pos_iff _).mpr (g.finite_residueField _)
  have hFB : Module.finrank k F ≤ b := by
    rw [← hDeg]
    exact hb P _
  obtain ⟨Q, hQ, hPow⟩ := exists_divisionPoint_of_divisionFibrePoint A n P t ht
  have hi : IsClosedImmersion i := isClosedImmersion_abelianDivisionFibrePoint A.toOver n P
  have hQF : geometricPointField (k := k) Q.left = F := by
    rw [hQ]
    exact geometricPointField_comp_of_surjectiveOnStalks t i
  have hRam (v : HeightOneSpectrum (𝓞 k)) (hv : v ∉ S) : Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal := by
    obtain ⟨M⟩ := hModel v hv
    rw [← hQF]
    exact geometricPointField_isUnramifiedIn_of_abelianDivision M n (hUnit v hv) P Q hPow
  let e : F →ₐ[k] L := IntermediateField.inclusion (hContains F hF hFB hRam)
  let j : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hj : (j ≫ s) ≫ g = Spec.algebraMap k L := by
    rw [Category.assoc, hs]
    exact Spec.map_algHom_comp_map_algebraMap e
  obtain ⟨q, _, hq⟩ := exists_divisionPoint_of_divisionFibrePoint A n P (j ≫ s) hj
  exact ⟨q, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- For any positive dividing integer the extra places at which it is not invertible
can be absorbed into the finite exceptional set. -/
theorem exists_uniform_abelian_division_field_of_goodReduction
    (A : AbelianVariety k) (n : ℕ) (hn : n ≠ 0)
    (S : Set (HeightOneSpectrum (𝓞 k))) (hS : S.Finite)
    (hModel : ∀ v ∉ S, Nonempty (AbelianDvrGroupModel A v)) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ IsGalois k L ∧
      ∀ P : U ⟶ A.toOver, ∃ q : Over.mk (Spec.algebraMap k L) ⟶ A.toOver,
        q ^ n = toUnit _ ≫ P := by
  let D := {v : HeightOneSpectrum (𝓞 k) | (n : 𝓞 k) ∈ v.asIdeal}
  have hD : D.Finite := by
    have hne : Ideal.span {(n : 𝓞 k)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hn
    refine (Ideal.finite_factors hne).subset ?_
    intro v hv
    exact Ideal.dvd_span_singleton.mpr hv
  refine exists_uniform_abelian_division_field A n
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) (S ∪ D) (hS.union hD) ?_ ?_
  · exact fun v hv ↦ hModel v (fun h ↦ hv (Or.inl h))
  · intro v hv
    have hu := IsLocalization.map_units (Localization.AtPrime v.asIdeal)
      (⟨(n : 𝓞 k), fun h ↦ hv (Or.inr h)⟩ : v.asIdeal.primeCompl)
    simpa only [map_natCast] using hu

#print axioms exists_uniform_abelian_division_field
#print axioms exists_uniform_abelian_division_field_of_goodReduction

end
end GonalityDensity
