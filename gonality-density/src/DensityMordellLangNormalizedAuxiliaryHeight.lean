import DensityMordellLangAuxiliaryBasisHeight
import DensityMordellLangNumeratorRankUpper

/-! # Affine coefficient bounds for a genuine normalized auxiliary section -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open NumberField Module Finset Matrix Height

namespace GonalityDensity

universe u

/-- At a nonzero pivot the affine height of the entire normalized vector
equals its original projective height, including zero entries. -/
theorem logHeightAff_div_nonzero_coordinate {k ι : Type*}
    [Field k] [NumberField k] [Finite ι] (z : ι → k) (p : ι) (hp : z p ≠ 0) :
    logHeightAff (fun j ↦ z j / z p) = logHeight z := by
  let z' := fun j ↦ z j / z p
  have he : z' = (z p)⁻¹ • z := by ext j; simp [z',div_eq_inv_mul]
  have hz : logHeight z' = logHeight z := by
    rw [he, logHeight_smul_eq_logHeight _ (inv_ne_zero hp)]
  change logHeightAff z' = _
  apply le_antisymm _ (hz ▸ logHeight_le_logHeightAff z')
  have hf : (fun i : Option ι ↦ i.elim 1 z') = z' ∘ (fun i : Option ι ↦ i.elim p id) := by
    funext j
    cases j <;> simp [z',hp]
  rw [logHeightAff_eq_log_mulHeightAff,mulHeightAff_def,← Height.logHeight_eq_log_mulHeight,hf,← hz]
  exact logHeight_comp_le _ _

/-- The basis construction gives a normalized nonzero auxiliary section
whose affine coefficient height is controlled by the ratio of actual ranks.
All coefficients use one common scaling across the entire tuple. -/
theorem exists_normalized_externalAuxiliarySection_on_basis
    {k α γ I : Type u} [Field k] [NumberField k] [Fintype α] [Fintype γ]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj) (p : I → Γ(M.obj, ⊤))
    (v : α → (I → Γ(E.obj, ⊤))) (hv : Submodule.span k (Set.range v) = ⊤)
    (A : Matrix γ α k)
    (hA : ∀ c : α → k, A *ᵥ c = 0 ↔
      externalAuxiliaryCompatibility (k := k) F M E e p (∑ t, c t • v t) = 0)
    (hCover : ⨆ j, M.obj.nonvanishingLocus (p j) = ⊤)
    (H K : ℝ) (hH : 0 ≤ H) (hMat : ∀ i, logHeight (A.row i) ≤ H)
    (hr : 0 < lineBundleSectionFinrank k (LineBundleClass.mk F))
    (hRatio : (finrank k (I → Γ(E.obj, ⊤)) : ℝ) ≤
      K * lineBundleSectionFinrank k (LineBundleClass.mk F)) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ ↪ α) (z : κ → k) (s : Γ(F.obj, ⊤)),
      Nat.card κ = finrank k (I → Γ(E.obj, ⊤)) ∧ s ≠ 0 ∧ (∃ i, z i = 1) ∧
        externalAuxiliaryNumeratorTuple (k := k) F M E e p s = ∑ t, z t • v (a t) ∧
        logHeightAff z ≤ siegelNumberFieldTerm k +
          K*((finrank ℚ k : ℝ)/2*Real.log (finrank k (I → Γ(E.obj, ⊤))) + H) := by
  classical
  obtain ⟨κ,hκ,a,c,s,ha,hs,hn,hh⟩ :=
    exists_small_externalAuxiliarySection_on_basis F M E e p v hv A hA hCover hr H hMat
  let N := externalAuxiliaryNumeratorTuple (k := k) F M E e p
  have hi : Function.Injective N := by
    intro x y heq
    apply (externalAuxiliaryCompatibilityKernelEquiv (k := k) F M E e p hCover).injective
    exact Subtype.ext heq
  obtain ⟨i,hi₀⟩ : ∃ t, (c t : k) ≠ 0 := by
    by_contra! h
    apply hs
    apply hi
    change externalAuxiliaryNumeratorTuple (k := k) F M E e p s = N 0
    rw [hn,map_zero]
    simp [h]
  let b := (c i : k)⁻¹
  let z (j : κ) := (c j : k) / (c i : k)
  have he : N (b • s) = ∑ t, z t • v (a t) := by
    rw [N.map_smul,hn,Finset.smul_sum]
    simp only [smul_smul,z,b,div_eq_inv_mul]
  let r := lineBundleSectionFinrank k (LineBundleClass.mk F)
  let u := finrank k (I → Γ(E.obj, ⊤))
  let T := (finrank ℚ k : ℝ)/2*Real.log (u:ℝ) + H
  have ur : u ≠ 0 := by
    have hu : 0 < Nat.card κ := by let : Nonempty κ := ⟨i⟩; exact Nat.card_pos
    change finrank k (I → Γ(E.obj, ⊤)) ≠ 0
    rw [← ha]; exact hu.ne'
  have hT : 0 ≤ T := add_nonneg (mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero ur))) hH
  have he' : ((u-r : ℕ):ℝ)*T ≤ (K*r)*T := by
    apply mul_le_mul_of_nonneg_right _ hT
    exact (by exact_mod_cast Nat.sub_le u r : (↑(u-r : ℕ):ℝ) ≤ u).trans hRatio
  have hBound : r*Height.logHeight (fun t ↦ (c t : k)) ≤ r*siegelNumberFieldTerm k + (K*r)*T :=
    hh.trans (add_le_add (le_rfl : (r:ℝ)*siegelNumberFieldTerm k ≤ _) he')
  have hz := logHeightAff_div_nonzero_coordinate (fun t ↦ (c t : k)) i hi₀
  refine ⟨κ,hκ,a,z,b • s,ha,smul_ne_zero (inv_ne_zero hi₀) hs,⟨i,div_self hi₀⟩,he,hz.trans_le ?_⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hr : (0:ℝ) < r)
  calc _ ≤ _ := hBound
       _ = (r:ℝ)*(siegelNumberFieldTerm k+K*T) := by ring

end GonalityDensity

#print axioms GonalityDensity.exists_normalized_externalAuxiliarySection_on_basis
