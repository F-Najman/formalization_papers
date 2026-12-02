import DensityMordellLangOriginalChartAffineCoordinates
import DensityMordellLangBlockAffineSubstitutionHeight
import DensityMordellLangFullChartJetCoordinates

/-! # The original numerator tuple evaluated on the full projection chart -/

open Finset MvPolynomial Finsupp Height AdmissibleAbsValues

namespace GonalityDensity

universe u

variable {k J : Type u} {κ : Type} [Field k] [NumberField k] [Fintype κ] [DecidableEq κ] [Finite J]
  {α σ : κ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] {n : κ → ℕ}

local notation "η[" i "]" => (σ i ⊕ Fin (n i))

/-- The actual inverse row substitutions, with none set to one independently
in each block, convert an original projective numerator to the full chart. -/
noncomputable def originalChartNumerator
    (b : ∀ i, Module.Basis (Option (η[i])) k (α i → k))
    (Q : MvPolynomial (Σ i, α i) k) : MvPolynomial (Σ i, η[i]) k :=
  aeval (fun j : Σ i, α i => rename (Sigma.mk j.1) (originalProjectionAffineForm (b j.1) j.2)) Q

/-- The affine substitution is exact under any product evaluation. Taking
the evaluation maps to be tensor-factor inclusions gives the actual chart
product, and composing with its Taylor map gives the formal numerator. -/
theorem aeval_originalChartNumerator
    {A : κ → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    {T : Type u} [CommRing T] [Algebra k T]
    (b : ∀ i, Module.Basis (Option (η[i])) k (α i → k))
    (y : ∀ i, η[i] → A i) (f : ∀ i, A i →ₐ[k] T)
    (Q : MvPolynomial (Σ i, α i) k) :
    aeval (fun j : Σ i, η[i] => f j.1 (y j.1 j.2)) (originalChartNumerator b Q) =
      aeval (fun j : Σ i, α i => f j.1
        (aeval (y j.1) (originalProjectionAffineForm (b j.1) j.2))) Q := by
  change ((aeval (fun j : Σ i, η[i] => f j.1 (y j.1 j.2))).comp (aeval _)) Q = _
  apply DFunLike.congr_fun
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply,aeval_X,aeval_rename]
  exact (MvPolynomial.comp_aeval_apply (y j.1) (f j.1) _).symm


private theorem coeff_rename_cases {s t : Type*} (e : s → t) (he : Function.Injective e)
    (F : MvPolynomial s k) (m : t →₀ ℕ) :
    (rename e F).coeff m = 0 ∨ ∃ d ∈ F.support, (rename e F).coeff m = F.coeff d := by
  classical
  by_cases h : (rename e F).coeff m = 0
  · exact Or.inl h
  · right
    have hs : m ∈ (rename e F).support := MvPolynomial.mem_support_iff.mpr h
    rw [support_rename_of_injective he] at hs
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨d,hd,coeff_rename_mapDomain e he F d⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For normalized projective numerator coefficients, the joint affine height
of the substituted family starts with their projective height and spends an
additional fixed cost per degree in each block. -/
theorem originalChartNumerator_degree_height
    (b : ∀ i, Module.Basis (Option (η[i])) k (α i → k))
    (Q : J → MvPolynomial (Σ i, α i) k) (R : κ → ℕ)
    (hQ : ∀ j, ∀ m ∈ (Q j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i)
    (hNorm : ∃ q : Σ j : J, (Q j).support, (Q q.1).coeff q.2 = 1) :
    let U j := originalChartNumerator b (Q j)
    let w (e : Σ j : J, (U j).support) := (U e.1).coeff e.2
    let q (e : Σ j : J, (Q j).support) := (Q e.1).coeff e.2
    let C i := logHeightAff (fun a : α i × Option (η[i]) => projectionFrameInverse (b i) a.1 a.2) +
      totalWeight k * (Fintype.card (Σ i, α i) + Fintype.card (Σ i, η[i]) + 1) * Real.log 2
    (∀ j, ∀ m ∈ (U j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i) ∧
    logHeightAff w ≤ Height.logHeight q + ∑ i, R i * C i ∧
    Height.logHeight w ≤ Height.logHeight q + ∑ i, R i * C i := by
  classical
  intro U w q C
  let L (a : Σ i, α i) : MvPolynomial (Σ i, η[i]) k := rename (Sigma.mk a.1) (originalProjectionAffineForm (b a.1) a.2)
  let x (i : κ) (e : α i × Option (η[i])) := projectionFrameInverse (b i) e.1 e.2
  have hL (a : Σ i, α i) (i : κ) : (L a).weightedTotalDegree
      (fun t : Σ i, η[i] => if t.1 = i then 1 else 0) ≤ if a.1 = i then 1 else 0 :=
    weightedTotalDegree_rename_blockAffine a.1 i _ (originalProjectionAffineForm_degree (b a.1) a.2)
  have hx (a : Σ i, α i) (m : (Σ i, η[i]) →₀ ℕ) :
      (L a).coeff m = 0 ∨ ∃ j, (L a).coeff m = x a.1 j := by
    let e : η[a.1] → (Σ i, η[i]) := @Sigma.mk κ (fun i => η[i]) a.1
    have he : Function.Injective e :=
      (Function.Embedding.sigmaMk (β := fun i => η[i]) a.1).injective
    rcases coeff_rename_cases e he (originalProjectionAffineForm (b a.1) a.2) m with
      h | ⟨d,hd,hd'⟩
    · exact Or.inl h
    · rcases originalProjectionAffineForm_coeff (b a.1) a.2 d with h | ⟨j,h⟩
      · exact (MvPolynomial.mem_support_iff.mp hd h).elim
      · exact Or.inr ⟨(a.2,j),hd'.trans h⟩
  have hdeg (j : J) : ∀ m ∈ (U j).support, ∀ i, monomialBlockDegree Sigma.fst m i ≤ R i :=
    monomialBlockDegree_aeval_le_of_blockAffine Sigma.fst Sigma.fst L (Q j) R hL (hQ j)
  have hh : logHeightAff w ≤ logHeightAff q + ∑ i, R i * C i :=
    logHeightAff_blockAffineSubstitution_joint_coefficients_le (κ := κ)
      (I := fun i => α i × Option (η[i])) Sigma.fst Sigma.fst L Q R x hL hx hQ
  obtain ⟨a,ha⟩ := hNorm
  rw [logHeightAff_eq_logHeight_of_normalized_coefficient q a ha] at hh
  exact ⟨hdeg,hh,(Height.logHeight_le_logHeightAff _).trans hh⟩

#print axioms aeval_originalChartNumerator
#print axioms originalChartNumerator_degree_height

end GonalityDensity
