import DensityCubeAbelianFaces
import DensityCubeAbelianProjectivity
import DensityCubePolarizedPullbacks

/-! # The cubical identity for line bundles on the actual abelian variety -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.MonObj TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type u} [Field k] (A : AbelianVariety k)

local notation "G" => A.toOver
local notation "Q" => G ⊗ G
local notation "T" => G ⊗ (G ⊗ G)
local notation "f" => (G).hom
local notation "S" => Spec (.of k)

set_option maxHeartbeats 5500000 in
/-- Triviality on the three actual group-product identity faces implies triviality of the
line-bundle class. This uses the geometric cube theorem after regrouping the product. -/
theorem lineBundleClass_eq_one_of_abelianIdentityFaces
    (hA : @Scheme.IsProjectiveOver k _ A.toScheme ⟨f⟩)
    (hQ : @Scheme.IsProjectiveOver k _ (Q).left ⟨(Q).hom⟩)
    (M : LineBundleClass (T).left)
    (h₁ : LineBundleClass.pullback (abelianCubeFace A 1 (fst (G) (G)) (snd (G) (G))).left M = 1)
    (h₂ : LineBundleClass.pullback (abelianCubeFace A (fst (G) (G)) 1 (snd (G) (G))).left M = 1)
    (h₃ : LineBundleClass.pullback (abelianCubeFace A (fst (G) (G)) (snd (G) (G)) 1).left M = 1) :
    M = 1 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective M
  let e := abelianCubeAssociator A
  let N := (InvertibleSheaf.pullback e.hom).obj L
  have hN₁ : LineBundleClass.pullback (abelianCubeGeometricMiddle A) (LineBundleClass.mk N) = 1 := by
    change LineBundleClass.pullback (abelianCubeGeometricMiddle A)
      (LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj L)) = 1
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
    exact (congrArg (fun j ↦ LineBundleClass.pullback j (LineBundleClass.mk L))
      (abelianCubeGeometricMiddle_comp_associator A)).trans h₂
  have hN₂ : LineBundleClass.pullback (abelianCubeGeometricFirst A) (LineBundleClass.mk N) = 1 := by
    change LineBundleClass.pullback (abelianCubeGeometricFirst A)
      (LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj L)) = 1
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
    exact (congrArg (fun j ↦ LineBundleClass.pullback j (LineBundleClass.mk L))
      (abelianCubeGeometricFirst_comp_associator A)).trans h₁
  have hN₃ : LineBundleClass.pullback (abelianCubeGeometricLast A) (LineBundleClass.mk N) = 1 := by
    change LineBundleClass.pullback (abelianCubeGeometricLast A)
      (LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj L)) = 1
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
    exact (congrArg (fun j ↦ LineBundleClass.pullback j (LineBundleClass.mk L))
      (abelianCubeGeometricLast_comp_associator A)).trans h₃
  let 𝒰 := A.toScheme.affineCover.finiteSubcover
  let U : 𝒰.I₀ → A.toScheme.Opens := fun i ↦ (𝒰.f i).opensRange
  have hUa : ∀ i, IsAffineOpen (U i) := fun i ↦ isAffineOpen_opensRange _
  have hU : (⊤ : A.toScheme.Opens) = ⨆ i, U i := 𝒰.iSup_opensRange.symm
  obtain ⟨i₀, hi₀⟩ := Opens.mem_iSup.mp (show A.zeroPoint ∈ ⨆ i, U i by rw [← hU]; trivial)
  have hi : Set.range A.zeroSection ⊆ U i₀ := by
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [ht, ← A.zeroPoint_def]
    exact hi₀
  let : ∀ i, IsAffine (U i).toScheme := fun i ↦ hUa i
  let : ∀ i, IsNoetherianRing Γ((U i).toScheme, ⊤) := fun i ↦ by
    have : IsLocallyNoetherian (U i).toScheme := isLocallyNoetherian_of_isOpenImmersion (U i).ι
    have : IsAffine (U i).toScheme := hUa i
    exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let : ∀ i, IsReduced Γ((U i).toScheme, ⊤) := fun i ↦ inferInstance
  have H := IsPullback.of_hasPullback (f) (f)
  have hz := A.zeroSection_comp_toOver_hom
  have hTriv := nonempty_iso_unit_projectiveProduct_of_threeFaces H A.zeroSection hz
    A.zeroSection hz (f) A.zeroSection hz U U hUa hUa hU hU i₀ hi i₀ hi hA hA hQ U hU.symm
    N hN₁ hN₂ hN₃
  have hClass : LineBundleClass.mk N = 1 := LineBundleClass.mk_eq_one_iff.mpr hTriv
  apply (pullback_eq_one_iff_of_isIso e.hom _).mp
  exact (LineBundleClass.pullback_mk e.hom L).trans hClass

/-- For a projective abelian group with its actual product, every line-bundle class is
cubical. No additional restriction hypothesis is required for the cube obstruction. -/
theorem cubicalLineBundleClass_of_projectiveAbelianVariety
    (hA : @Scheme.IsProjectiveOver k _ A.toScheme ⟨f⟩)
    (hQ : @Scheme.IsProjectiveOver k _ (Q).left ⟨(Q).hom⟩)
    (L : LineBundleClass A.toScheme) : CubicalLineBundleClass A L :=
  cubicalLineBundleClass_of_identityFaceTriviality A
    (lineBundleClass_eq_one_of_abelianIdentityFaces A hA hQ) L

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A closed embedding of an abelian variety into polynomial projective space suffices to
obtain the actual cubical identity. The projectivity of the double product follows from
the same embedding and Segre. -/
theorem cubicalLineBundleClass_of_projectiveEmbedding
    {σ : Type u} [Finite σ]
    (i : A.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = f)
    (L : LineBundleClass A.toScheme) : CubicalLineBundleClass A L :=
  cubicalLineBundleClass_of_projectiveAbelianVariety A
    (isProjectiveOver_of_polynomialClosedEmbedding (f) i hi)
    (isProjectiveOver_selfProduct_of_polynomialClosedEmbedding (f) i hi) L

#print axioms lineBundleClass_eq_one_of_abelianIdentityFaces
#print axioms cubicalLineBundleClass_of_projectiveAbelianVariety
#print axioms cubicalLineBundleClass_of_projectiveEmbedding

end
end GonalityDensity
