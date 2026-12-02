import DensityMordellLangSectionBasisSiegel
import DensityMordellLangAuxiliaryFrameKernel

/-! # A small genuine auxiliary section in a basis of its external numerators -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open NumberField Module Finset Matrix Height

namespace GonalityDensity

universe u

variable {k α γ I : Type u} [Field k] [NumberField k] [Fintype α] [Fintype γ]
  {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
  (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj) (p : I → Γ(M.obj, ⊤))

set_option quotPrecheck false
local notation "V" => I → Γ(E.obj, ⊤)

/-- A matrix which detects compatibility of a spanning family of external
numerators gives a genuine nonzero section. Siegel's exponent uses the
dimension of the numerator space and the actual h⁰(F), even for a
redundant ambient family of monomials. -/
theorem exists_small_externalAuxiliarySection_on_basis
    (v : α → V) (hv : Submodule.span k (Set.range v) = ⊤)
    (A : Matrix γ α k)
    (hA : ∀ c : α → k, A *ᵥ c = 0 ↔
      externalAuxiliaryCompatibility (k := k) F M E e p (∑ t, c t • v t) = 0)
    (hCover : ⨆ j, M.obj.nonvanishingLocus (p j) = ⊤)
    (hr : 0 < lineBundleSectionFinrank k (LineBundleClass.mk F))
    (H : ℝ) (hH : ∀ i, logHeight (A.row i) ≤ H) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ ↪ α) (z : κ → 𝓞 k) (s : Γ(F.obj, ⊤)),
      Nat.card κ = finrank k V ∧ s ≠ 0 ∧
        externalAuxiliaryNumeratorTuple (k := k) F M E e p s = ∑ t, (z t : k) • v (a t) ∧
        (lineBundleSectionFinrank k (LineBundleClass.mk F) : ℝ) * logHeight (fun t ↦ (z t : k)) ≤
          lineBundleSectionFinrank k (LineBundleClass.mk F) * siegelNumberFieldTerm k +
            (finrank k V - lineBundleSectionFinrank k (LineBundleClass.mk F) : ℕ) *
              ((finrank ℚ k : ℝ)/2*Real.log (finrank k V) + H) := by
  classical
  let C := externalAuxiliaryCompatibility (k := k) F M E e p
  let w (t : α) (i : γ) := A i t
  have hw (c : α → k) : ∑ t, c t • w t = A *ᵥ c := by
    funext i
    simp [w,Finset.sum_apply,Matrix.mulVec,dotProduct,mul_comm]
  obtain ⟨test,ht⟩ := exists_linearMap_on_columns_of_relation_implication v w
    (fun c h ↦ (hw c).trans ((hA c).mpr (by rw [h,map_zero])))
  have hsum (c : α → k) : test (∑ t, c t • v t) = A *ᵥ c := by
    rw [map_sum]
    simp only [test.map_smul,ht]
    exact hw c
  have hk : LinearMap.ker test = LinearMap.ker C := by
    ext x
    have hx : x ∈ Submodule.span k (Set.range v) := by rw [hv]; exact Submodule.mem_top
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    simpa only [LinearMap.mem_ker,hsum] using (hA c)
  have hc : finrank k (LinearMap.ker test) = lineBundleSectionFinrank k (LineBundleClass.mk F) :=
    (congrArg (fun S : Submodule k V ↦ finrank k S) hk).trans
      (finrank_externalAuxiliaryCompatibilityKernel F M E e p hCover)
  obtain ⟨κ,hκ,a,z,ha,_,hz,hn,hh⟩ := exists_small_section_in_spanning_columns v hv test
    (by rwa [hc]) H (fun i ↦ by simpa only [ht,w,Matrix.row] using hH i)
  rw [hk] at hz
  let num := ∑ t, (z t : k) • v (a t)
  let N := externalAuxiliaryCompatibilityKernelEquiv (k := k) F M E e p hCover
  obtain ⟨s,hs⟩ := N.surjective (⟨num,hz⟩ : LinearMap.ker C)
  have hrep := congrArg Subtype.val hs
  change externalAuxiliaryNumeratorTuple (k := k) F M E e p s = num at hrep
  refine ⟨κ,hκ,a,z,s,ha,fun h ↦ hn ?_,hrep,by rwa [hc] at hh⟩
  change num = 0
  rw [← hrep,h,map_zero]

end GonalityDensity

#print axioms GonalityDensity.exists_small_externalAuxiliarySection_on_basis
