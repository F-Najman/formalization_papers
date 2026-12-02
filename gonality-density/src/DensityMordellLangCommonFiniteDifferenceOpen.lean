import DensityMordellLangGeometricFiniteFibre
import DensityMordellLangReducedWeightedGeometry
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # A common unit-difference finite open for every descending subproduct -/

open CategoryTheory Limits AlgebraicGeometry Set TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace GonalityDensity

universe u

/-- A fibre in the preimage of a finite image open stays finite on every
compatible injective source. Properness then gives a finite image open for the
new map. -/
theorem finite_open_toImage_of_compatible_injective_source
    {X Y T : Scheme.{u}} (d : X ⟶ T) (a : Y ⟶ X) (e : Y ⟶ T)
    (h : e = a ≫ d) (ha : Function.Injective a) [IsProper e]
    (V : d.image.Opens) [IsFinite (d.toImage ∣_ V)]
    (p : Y) (hp : d.toImage (a p) ∈ V) :
    ∃ U : e.image.Opens, e.toImage p ∈ U ∧
      IsFinite (e.toImage ∣_ U) ∧ Surjective (e.toImage ∣_ U) := by
  let v : V.toScheme := ⟨d.toImage (a p), hp⟩
  have hFinImg : (d.toImage ⁻¹' {d.toImage (a p)}).Finite :=
    finite_fibre_of_finite_cartesian_fibre (isPullback_morphismRestrict d.toImage V).flip v
      ((d.toImage ∣_ V).finite_preimage_singleton v)
  have heq : d.toImage ⁻¹' {d.toImage (a p)} = d ⁻¹' {d (a p)} := by
    ext x
    change (d.toImage x = d.toImage (a p)) ↔ d x = d (a p)
    have hι (q : X) : d.imageι (d.toImage q) = d q :=
      by simpa only [Scheme.Hom.comp_apply] using
        (congrArg (fun h : X ⟶ T => h q) d.toImage_imageι)
    rw [← hι x, ← hι (a p)]
    exact ⟨congrArg d.imageι, fun hh => d.imageι.injective hh⟩
  have hFin : (e ⁻¹' {e p}).Finite := by
    rw [heq] at hFinImg
    have href : e ⁻¹' {e p} = a ⁻¹' (d ⁻¹' {d (a p)}) := by
      ext q
      simp only [h, Scheme.Hom.comp_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [href]
    exact hFinImg.preimage ha.injOn
  exact exists_finite_surjective_restrict_toImage_of_finite_fibre e p hFin

/-- Factorwise closed embeddings give an injective map of the underlying
schemes of their relative products. -/
theorem injective_piMap_left_of_closedImmersion
    {S : Scheme.{u}} {I : Type} [Finite I] {Y X : I → Over S}
    (a : ∀ i, Y i ⟶ X i) [∀ i, IsClosedImmersion (a i).left] :
    Function.Injective (Limits.Pi.map a).left := by
  let : ∀ i, Mono (a i) := fun i => Over.mono_of_mono_left (a i)
  exact (Limits.Pi.map a).left.injective

variable {k : Type u} [Field k] {J : AbelianVariety k} {n : ℕ}

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => J.toOver

/-- The weighted differences commute with factorwise maps over the abelian
variety, including when descending factors have positive-dimensional stabilizer. -/
theorem weightedAbelianDifference_comp_piMap
    {Y X : Fin (n+1) → Over B} (a : ∀ i, Y i ⟶ X i) (j : ∀ i, X i ⟶ G)
    (w : Fin (n+1) → ℕ) :
    weightedAbelianDifference (fun i => a i ≫ j i) w =
      Limits.Pi.map a ≫ weightedAbelianDifference j w := by
  apply Pi.hom_ext
  intro i
  simp only [weightedAbelianDifference, variedAbelianDifference, Category.assoc,
    Limits.Pi.lift_comp_π, GrpObj.comp_div, Limits.Pi.map_π_assoc]

/-- Every closed subproduct through the preimage of the original finite
unit-weight difference open has a finite open in its own difference image. -/
theorem unit_difference_finite_open_of_closed_subproduct
    {Y X : Fin (n+1) → Over B} (a : ∀ i, Y i ⟶ X i)
    [∀ i, IsClosedImmersion (a i).left]
    (j : ∀ i, X i ⟶ G) [∀ i, IsClosedImmersion (j i).left] :
    let d := (weightedAbelianDifference j (fun _ => 1)).left
    let e := (weightedAbelianDifference (fun i => a i ≫ j i) (fun _ => 1)).left
    ∀ (V : d.image.Opens) [IsFinite (d.toImage ∣_ V)] (p : (∏ᶜ Y).left),
      d.toImage ((Limits.Pi.map a).left p) ∈ V →
      ∃ U : e.image.Opens, e.toImage p ∈ U ∧
        IsFinite (e.toImage ∣_ U) ∧ Surjective (e.toImage ∣_ U) := by
  intro d e V _ p hp
  have h : e = (Limits.Pi.map a).left ≫ d :=
    congrArg Over.Hom.left (weightedAbelianDifference_comp_piMap a j _)
  have : ∀ i, IsClosedImmersion ((a i ≫ j i).left) := fun i => by
    rw [Over.comp_left]
    infer_instance
  have : IsProper e := by
    dsimp only [e]
    simpa [weightedAbelianDifference] using
      isProper_variedAbelianDifference (fun i => a i ≫ j i)
  exact finite_open_toImage_of_compatible_injective_source d (Limits.Pi.map a).left e h
    (injective_piMap_left_of_closedImmersion a) V p hp

/-- There is one nonempty source open on the original reduced product
which furnishes the finite-open hypothesis for every closed descending
subproduct with a point in that source open. -/
theorem exists_common_unit_difference_open_of_reducedSubvariety
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L]
    (J : AbelianVariety k) (Z : Set J.toScheme) (hZ : IsClosed Z)
    (hInt : GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom)
    (hStab : (translationStabilizerLocus (J.baseChange L)
      ((pullback.fst J.toOver.hom (Spec.algebraMap k L)) ⁻¹' Z)).Finite) :
    ∃ n : ℕ, 0 < n ∧
    let X (_ : Fin (n+1)) := mordellLangReducedSubvariety J Z hZ
    let j (i : Fin (n+1)) : X i ⟶ J.toOver := mordellLangReducedInclusion J Z hZ
    ∃ W : ((∏ᶜ X).left).Opens, (W : Set (∏ᶜ X).left).Nonempty ∧
      ∀ {Y : Fin (n+1) → Over B} (a : ∀ i, Y i ⟶ X i)
        [∀ i, IsClosedImmersion (a i).left] (p : (∏ᶜ Y).left),
      (Limits.Pi.map a).left p ∈ W →
      let e := (weightedAbelianDifference (fun i => a i ≫ j i) (fun _ => 1)).left
      ∃ U : e.image.Opens, e.toImage p ∈ U ∧
        IsFinite (e.toImage ∣_ U) ∧ Surjective (e.toImage ∣_ U) := by
  let i := mordellLangReducedInclusion J Z hZ
  let : IsClosedImmersion i.left := isClosedImmersion_mordellLangReducedInclusion J Z hZ
  let : GeometricallyIntegral (mordellLangReducedSubvariety J Z hZ).hom := hInt
  have hRange : Set.range ((Over.pullback (Spec.algebraMap k L)).map i).left =
      (pullback.fst J.toOver.hom (Spec.algebraMap k L)) ⁻¹' Z := by
    rw [Scheme.Pullback.range_fst_of_isPullback
      (Over.isPullback_pullback_map_left (Spec.algebraMap k L) i)]
    rw [show Set.range i.left = Z from range_mordellLangReducedInclusion J Z hZ]
  obtain ⟨n,hn,hFin⟩ :=
    exists_finite_open_weightedAbelianDifference_of_geometricallyIntegral (L := L) i
      (hRange.symm ▸ hStab)
  refine ⟨n,hn,?_⟩
  intro X j
  let d := (weightedAbelianDifference j (fun _ => 1)).left
  have hj : ∀ i, IsClosedImmersion (j i).left := fun _ =>
    isClosedImmersion_mordellLangReducedInclusion J Z hZ
  obtain ⟨V,hV,hFinite,_⟩ := hFin (fun _ => 1) (fun _ => Nat.one_pos)
  let : IsFinite (d.toImage ∣_ V) := hFinite
  have hProper : IsProper d := by
    dsimp only [d]
    simpa [weightedAbelianDifference] using @isProper_variedAbelianDifference k _ J n X j hj
  have hClosed : IsClosed (Set.range d) := d.isClosedMap.isClosed_range
  have hSurj := d.toImage_surjective_of_isClosed_range hClosed
  refine ⟨d.toImage ⁻¹ᵁ V, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := hV
    obtain ⟨x,hx⟩ := hSurj v
    exact ⟨x, by simpa [Scheme.Hom.mem_preimage, hx] using hv⟩
  · intro Y a ha p hp
    exact @unit_difference_finite_open_of_closed_subproduct k _ J n Y X a ha j hj V hFinite p hp

#print axioms finite_open_toImage_of_compatible_injective_source
#print axioms injective_piMap_left_of_closedImmersion
#print axioms unit_difference_finite_open_of_closed_subproduct
#print axioms exists_common_unit_difference_open_of_reducedSubvariety

end GonalityDensity
