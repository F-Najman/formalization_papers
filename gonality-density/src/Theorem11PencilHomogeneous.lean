import Theorem11PencilClosedFiber
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Two homogeneous coordinates over a local base -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

/-- Two homogeneous forms of the same positive degree cover a proper relative
scheme mapping to a projective spectrum if the closed fibre is an integral
Noetherian curve. No infinitude hypothesis on the residue field is needed. -/
theorem exists_homogeneous_basicOpen_pair_of_localClosedFibre
    {R A σ : Type u} [CommRing R] [IsLocalRing R] [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}}
    (q : X ⟶ Spec (.of R)) [IsProper q] (j : X ⟶ Proj 𝒜)
    {C : Scheme.{u}} (p : C ⟶ X) (r : C ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    (hC : IsPullback p r q (CommRingCat.localClosedPoint (.of R)))
    [IrreducibleSpace C] [TopologicalSpace.NoetherianSpace C]
    (hDim : topologicalKrullDim C ≤ 1) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, ∃ b ∈ 𝒜 n,
      (j ⁻¹ᵁ Proj.basicOpen 𝒜 a) ⊔ (j ⁻¹ᵁ Proj.basicOpen 𝒜 b) = ⊤ := by
  let s := CommRingCat.localClosedPoint (.of R)
  let z := j (p (genericPoint C))
  obtain ⟨m, hm, a, ha, hza, -⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (W := ⊤) (Set.finite_singleton z) (by simp)
  let U := (p ≫ j) ⁻¹ᵁ Proj.basicOpen 𝒜 a
  have hz : genericPoint C ∈ U := hza (Set.mem_singleton z)
  let T := (U : Set C)ᶜ
  have hT : T.Finite := Scheme.finite_of_isClosed_of_genericPoint_notMem hDim
    U.isOpen.isClosed_compl (not_not_intro hz)
  obtain ⟨l, hl, b, hb, hTb, -⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (W := ⊤) (hT.image (p ≫ j)) (by simp)
  refine ⟨m * l, Nat.mul_pos hm hl, a ^ l, ?_, b ^ m, ?_, ?_⟩
  · simpa [mul_comm] using SetLike.pow_mem_graded l ha
  · exact SetLike.pow_mem_graded m hb
  rw [Proj.basicOpen_pow _ _ _ hl, Proj.basicOpen_pow _ _ _ hm]
  apply opens_eq_top_of_covers_localClosedFibre q
  intro x hx
  let t : Spec (.of (IsLocalRing.ResidueField R)) := default
  have htx : q x = s t := by rw [CommRingCat.localClosedPoint_apply, hx]
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    hC x t htx
  rw [← hy]
  by_cases hu : y ∈ U
  · apply (show (j ⁻¹ᵁ Proj.basicOpen 𝒜 a) ≤ _ from le_sup_left)
    exact hu
  · apply (show (j ⁻¹ᵁ Proj.basicOpen 𝒜 b) ≤ _ from le_sup_right)
    exact hTb ⟨y, hu, rfl⟩

#print axioms exists_homogeneous_basicOpen_pair_of_localClosedFibre

end GonalityDensity
