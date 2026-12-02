import DensityPicardNonspecialLocus
import DensityAtThreeIntersection

/-!
# Constancy of line-bundle degrees on rational fibres

The Euler degree on a rational fibre agrees with that on its residue-field
model. A flat projective curve over a connected affine base consequently has
the same degree at every rational fibre with a common ground field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]

local notation "f" => (X ↘ Spec (CommRingCat.of R))

private theorem eulerDegree_rationalFiber_eq_residueFiber
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (φ : R →ₐ[K] K) (j : Y ⟶ X)
    (hj : IsPullback j (Y ↘ Spec (.of K)) f (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (L : LineBundleClass X) :
    let p : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
    letI : p.asIdeal.IsPrime := p.isPrime
    let r := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    letI : (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
      ⟨pullback.snd f r⟩
    LineBundleClass.eulerDegree K (LineBundleClass.pullback j L) =
      LineBundleClass.eulerDegree p.asIdeal.ResidueField
        (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L) := by
  let p : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let r := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let d := Y ↘ Spec (.of K)
  have hnonzero : p.asIdeal.primeCompl ≤ (IsUnit.submonoid K).comap φ := by
    intro t ht
    change φ t ≠ 0 at ht
    exact isUnit_iff_ne_zero.mpr ht
  let a := Ideal.ResidueField.liftₐ p.asIdeal φ le_rfl hnonzero
  let : Algebra p.asIdeal.ResidueField K := a.toRingHom.toAlgebra
  let u := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField K))
  have hu : u ≫ r = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact Ideal.ResidueField.liftₐ_algebraMap p.asIdeal φ le_rfl hnonzero t
  let v := pullback.lift j (d ≫ u) (by rw [Category.assoc, hu]; exact hj.w)
  let : (projectiveResidueFiber (X := X) p).Over (Spec (.of p.asIdeal.ResidueField)) :=
    ⟨pullback.snd f r⟩
  have hv : IsPullback v d (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField)) u := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f r) ?_ ?_ (IsPullback.of_hasPullback f r)
    · simpa only [v, pullback.lift_fst, hu] using hj
    · exact pullback.lift_snd _ _ _
  have : Scheme.IsProjectiveOver p.asIdeal.ResidueField (X := projectiveResidueFiber (X := X) p) :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (R := R) (X := X)
      (Y := projectiveResidueFiber (X := X) p) (IsPullback.of_hasPullback f r)
  have : CompactSpace (projectiveResidueFiber (X := X) p) :=
    QuasiCompact.compactSpace_of_compactSpace
      (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField))
  have : QuasiSeparatedSpace (projectiveResidueFiber (X := X) p) :=
    quasiSeparatedSpace_of_quasiSeparated
      (projectiveResidueFiber (X := X) p ↘ Spec (.of p.asIdeal.ResidueField))
  have heq := LineBundleClass.eulerDegree_pullback hv
    (LineBundleClass.pullback (projectiveResidueFiberMap (X := X) p) L)
  have hvj : v ≫ projectiveResidueFiberMap (X := X) p = j := pullback.lift_fst _ _ _
  simpa only [LineBundleClass.pullback_comp, hvj] using heq

/-- In a flat projective family of curves on a connected affine scheme, the
Euler degrees of an actual line bundle agree on any two rational fibres. -/
theorem eulerDegree_rationalFibers_eq_of_flat_projective
    [IsNoetherianRing R] [PreconnectedSpace (PrimeSpectrum R)] [Flat f]
    [RelativeDimensionLE 1 f]
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of K))] [Z.Over (Spec (.of K))]
    (φ ψ : R →ₐ[K] K) (j : Y ⟶ X) (i : Z ⟶ X)
    (hj : IsPullback j (Y ↘ Spec (.of K)) f (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hi : IsPullback i (Z ↘ Spec (.of K)) f (Spec.map (CommRingCat.ofHom ψ.toRingHom)))
    (L : LineBundleClass X) :
    LineBundleClass.eulerDegree K (LineBundleClass.pullback j L) =
      LineBundleClass.eulerDegree K (LineBundleClass.pullback i L) := by
  have hd (p : PrimeSpectrum R) : topologicalKrullDim (projectiveResidueFiber (X := X) p) ≤ 1 := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    have hs : RelativeDimensionLE 1 (pullback.snd f s) := inferInstance
    exact (relativeDimensionLE_iff_of_field _).mp hs
  rw [eulerDegree_rationalFiber_eq_residueFiber φ j hj L,
    eulerDegree_rationalFiber_eq_residueFiber ψ i hi L]
  exact (isLocallyConstant_lineBundle_eulerDegree_residueFiber hd L).apply_eq_of_preconnectedSpace _ _

section Product

open Scheme

variable {k : Type u} [Field k] {A C : Scheme.{u}}
  [A.Over (Spec (.of k))] [C.Over (Spec (.of k))]
  [A.IsProjectiveOver k] [C.IsProjectiveOver k] [IsIntegral A]
  [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

local notation "a" => (A ↘ Spec (CommRingCat.of k))
local notation "c" => (C ↘ Spec (CommRingCat.of k))

/-- The degree of an ambient line bundle on a rational fibre of the constant
curve over an integral projective parameter is independent of the parameter. -/
theorem eulerDegree_productFibers_eq
    (x y : Spec (.of k) ⟶ A)
    (hx : x ≫ a = 𝟙 _) (hy : y ≫ a = 𝟙 _)
    (L : LineBundleClass (pullback a c)) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback (productFiber a c x hx) L) =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback (productFiber a c y hy) L) := by
  classical
  let w : Spec (.of k) := IsLocalRing.closedPoint k
  let pts : Set A := {x w, y w}
  have hpts : pts.Finite := by simp [pts]
  obtain ⟨U, hU, hMem, -⟩ := A.exists_isAffineOpen_superset_of_isProjectiveOver k
    (W := ⊤) hpts (by simp)
  let R := ↥Γ(A, U)
  let : Algebra k R := (a).sectionsAlgebra U
  let chart : Spec (.of R) ⟶ A := hU.fromSpec
  let e := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hchart : chart ≫ a = e := (a).fromSpec_toSpec hU
  have : chart.IsOver (Spec (.of k)) := ⟨hchart⟩
  have : IsOpenImmersion chart := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nonempty (Spec (.of R)) := by
    have h : x w ∈ Set.range chart := by
      rw [show Set.range chart = U from hU.range_fromSpec]
      exact hMem (by simp [pts])
    obtain ⟨z, _⟩ := h
    exact ⟨z⟩
  have : IrreducibleSpace (PrimeSpectrum R) := chart.isOpenEmbedding.irreducibleSpace
  have represent (z : Spec (.of k) ⟶ A) (hz : z ≫ a = 𝟙 _) (hU' : z w ∈ U) :
      ∃ φ : R →ₐ[k] k, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart = z := by
    have : z.IsOver (Spec (.of k)) := ⟨by
      rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      exact hz⟩
    have hrange : Set.range z ⊆ Set.range chart := by
      rintro _ ⟨s, rfl⟩
      rw [show Set.range chart = U from hU.range_fromSpec, Subsingleton.elim s w]
      exact hU'
    obtain ⟨φ, hφ, -⟩ := existsUnique_spec_map_comp_eq_of_range_subset
      (R := k) (A := R) (B := k) chart z hrange
    exact ⟨φ, hφ⟩
  obtain ⟨φ, hφ⟩ := represent x hx (hMem (by simp [pts]))
  obtain ⟨ψ, hψ⟩ := represent y hy (hMem (by simp [pts]))
  let X' := pullback e c
  let f' := pullback.fst e c
  let : X'.Over (Spec (.of R)) := ⟨f'⟩
  have : X'.IsProjectiveOver R :=
    isProjectiveOver_of_isPullbackSpecAlgebraMap (IsPullback.of_hasPullback e c).flip
  have : Flat (X' ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.fst e c))
  have : RelativeDimensionLE 1 (X' ↘ Spec (.of R)) :=
    RelativeDimensionLE.of_isPullback (IsPullback.of_hasPullback e c).flip
  let v : X' ⟶ pullback a c :=
    pullback.map e c a c chart (𝟙 _) (𝟙 _) (by simp [hchart]) (by simp)
  have hφ' : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ e = 𝟙 _ := by
    rw [← hchart, ← Category.assoc, hφ, hx]
  have hψ' : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e = 𝟙 _ := by
    rw [← hchart, ← Category.assoc, hψ, hy]
  let j := productFiber e c _ hφ'
  let i := productFiber e c _ hψ'
  have hj : j ≫ v = productFiber a c x hx := by
    apply pullback.hom_ext
    · simp [j, v, productFiber]
      exact congrArg ((c) ≫ ·) hφ
    · simp [j, v, productFiber]
  have hi : i ≫ v = productFiber a c y hy := by
    apply pullback.hom_ext
    · simp [i, v, productFiber]
      exact congrArg ((c) ≫ ·) hψ
    · simp [i, v, productFiber]
  have heq := eulerDegree_rationalFibers_eq_of_flat_projective φ ψ j i
    (isPullback_productFiber e c _ hφ') (isPullback_productFiber e c _ hψ')
    (LineBundleClass.pullback v L)
  simpa only [LineBundleClass.pullback_comp, hj, hi] using heq

end Product

#print axioms eulerDegree_rationalFibers_eq_of_flat_projective
#print axioms eulerDegree_productFibers_eq

end
end GonalityDensity
