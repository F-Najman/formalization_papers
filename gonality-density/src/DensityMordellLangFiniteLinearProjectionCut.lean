import DensityMordellLangPolynomialFormBounds
import DensityMordellLangBoundedAffineAvoidance
import DensityMordellLangProjectiveZeroLocus
import DensityHyperplaneNonempty
import DensityMordellLangMordellWeilFromTwists

/-! # Arithmetic of homogeneous equations pulled back along linear projections -/

namespace GonalityDensity

open Finset MvPolynomial Height AdmissibleAbsValues

variable {k σ ι : Type*} [Field k] [Fintype σ]

noncomputable def projectionLinearForm (M : ι → σ → k) (i : ι) : MvPolynomial σ k :=
  ∑ j, C (M i j) * X j

noncomputable def projectionPullback (M : ι → σ → k) : MvPolynomial ι k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (projectionLinearForm M)

private theorem projectionLinearForm_coeff (M : ι → σ → k) (i : ι) (a : σ →₀ ℕ) :
    (projectionLinearForm M i).coeff a = 0 ∨
      ∃ j, a = Finsupp.single j 1 ∧ (projectionLinearForm M i).coeff a = M i j := by
  classical
  by_cases h : ∃ j, a = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := h
    right
    refine ⟨j, rfl, ?_⟩
    simp [projectionLinearForm, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  · left
    push Not at h
    simp [projectionLinearForm, coeff_C_mul, coeff_X, fun j ↦ (h j).symm]

theorem projectionPullback_homogeneous (M : ι → σ → k) {T : MvPolynomial ι k} {d : ℕ}
    (hT : T.IsHomogeneous d) : (projectionPullback M T).IsHomogeneous d := by
  change (MvPolynomial.aeval (projectionLinearForm M) T).IsHomogeneous d
  have hL (i : ι) : (projectionLinearForm M i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_X k j).C_mul _
  simpa using hT.aeval (projectionLinearForm M) hL

theorem projectionPullback_eval {L : Type*} [Field L] [Algebra k L]
    (M : ι → σ → k) (z : σ → L) (T : MvPolynomial ι k) :
    MvPolynomial.aeval z (projectionPullback M T) =
      MvPolynomial.aeval (fun i ↦ ∑ j, algebraMap k L (M i j) * z j) T := by
  change MvPolynomial.aeval z (MvPolynomial.aeval (projectionLinearForm M) T) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp [projectionLinearForm]

/-- Dominance on the homogeneous coordinate ring ensures that a nonzero equation
pulls back to a proper equation. -/
theorem projectionPullback_notMem (M : ι → σ → k) (I : Ideal (MvPolynomial σ k))
    (hdom : Function.Injective ((Ideal.Quotient.mkₐ k I).comp (projectionPullback M)))
    {T : MvPolynomial ι k} (hT : T ≠ 0) : projectionPullback M T ∉ I := by
  intro h
  exact hT (hdom (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h :
    Ideal.Quotient.mk I (projectionPullback M T) = 0)))

variable [Fintype ι] [Height.AdmissibleAbsValues k]

/-- Pullback preserves projective coefficient height up to the expected linear
cost in the projection matrix height and its monomial expansion. -/
theorem logHeight_projectionPullback_le [Nonempty σ]
    (M : ι → σ → k) (hM : (fun ij : ι × σ ↦ M ij.1 ij.2) ≠ 0)
    {T : MvPolynomial ι k} (hT₀ : T ≠ 0) {d : ℕ} (hT : T.IsHomogeneous d) :
    (projectionPullback M T).logHeight ≤
      d * Height.logHeight (fun ij : ι × σ ↦ M ij.1 ij.2) + T.logHeight +
      totalWeight k *
        Real.log ((T.support.card : ℝ) * (Fintype.card σ : ℝ) ^ d) := by
  classical
  let Q : MvPolynomial ι (MvPolynomial σ k) := T.map C
  have hQ : Q.IsHomogeneous d := hT.map _
  have hs : Q.support = T.support := support_map_of_injective T (C_injective σ k)
  have heval : MvPolynomial.eval (projectionLinearForm M) Q = projectionPullback M T := by
    simp [Q, projectionPullback, aeval_def, eval_map]
  let x : ι × σ → k := fun ij ↦ M ij.1 ij.2
  let y : T.support → k := fun m ↦ T.coeff m
  have hy : y ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hT₀
    exact Function.ne_iff.mpr ⟨⟨m, hm⟩, mem_support_iff.mp hm⟩
  have hxC (i : ι) (a : σ →₀ ℕ) :
      (projectionLinearForm M i).coeff a = 0 ∨
      ∃ u, (projectionLinearForm M i).coeff a = x u := by
    rcases projectionLinearForm_coeff M i a with h | ⟨j, -, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨(i, j), hj⟩
  have hyC (m : ι →₀ ℕ) (a : σ →₀ ℕ) :
      (Q.coeff m).coeff a = 0 ∨ ∃ u, (Q.coeff m).coeff a = y u := by
    by_cases hm : m ∈ T.support
    · by_cases ha : a = 0
      · exact Or.inr ⟨⟨m, hm⟩, by simp [Q, coeff_map, y, ha]⟩
      · exact Or.inl (by simp [Q, coeff_map, coeff_C, Ne.symm ha])
    · exact Or.inl (by simp [Q, coeff_map, notMem_support_iff.mp hm])
  have hcardP (i : ι) : (projectionLinearForm M i).support.card ≤ Fintype.card σ := by
    calc
      _ ≤ ((Finset.univ : Finset σ).image (fun j ↦ Finsupp.single j 1)).card := by
        apply Finset.card_le_card
        intro a ha
        rcases projectionLinearForm_coeff M i a with h | ⟨j, e, _⟩
        · exact (mem_support_iff.mp ha h).elim
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩
      _ ≤ _ := Finset.card_image_le.trans (by simp)
  have hcQ (m : ι →₀ ℕ) (hm : m ∈ Q.support) : (Q.coeff m).support.card ≤ 1 := by
    rw [hs] at hm
    simp [Q, coeff_map, support_C, mem_support_iff.mp hm]
  have h := logHeight_eval_polynomialForm_le Q (projectionLinearForm M) hQ x y hM hy hxC hyC
    (Fintype.card_pos : 1 ≤ Fintype.card σ) le_rfl
    (Finset.card_pos.mpr (support_nonempty.mpr hT₀)) (le_of_eq (congrArg Finset.card hs))
    hcardP hcQ
  rw [heval] at h
  simpa [x, y, MvPolynomial.logHeight_eq_coeff T T.support (fun _ hm ↦ hm)] using h

/-- The archimedean expansion term is linear in the degree, uniformly over
all equations on a fixed target projective space. -/
theorem logHeight_projectionPullback_le_degree [Nonempty σ]
    (M : ι → σ → k) (hM : (fun ij : ι × σ ↦ M ij.1 ij.2) ≠ 0)
    {T : MvPolynomial ι k} (hT₀ : T ≠ 0) {d : ℕ} (hT : T.IsHomogeneous d) :
    (projectionPullback M T).logHeight ≤ T.logHeight +
      d * (Height.logHeight (fun ij : ι × σ ↦ M ij.1 ij.2) +
        totalWeight k * ((Fintype.card ι : ℝ) * Real.log 2 +
          Real.log (Fintype.card σ))) := by
  classical
  have hb : T.support.card ≤ 2 ^ (Fintype.card ι * d) := by
    refine (card_support_le_two_pow T).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      _ ≤ ∑ _i : ι, d :=
        Finset.sum_le_sum (fun i _ ↦ (degreeOf_le_totalDegree T i).trans_eq (hT.totalDegree hT₀))
      _ = _ := by simp
  have hcard : (0 : ℝ) < T.support.card := by
    exact_mod_cast Finset.card_pos.mpr (support_nonempty.mpr hT₀)
  have hsource : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hlog := Real.log_le_log hcard (by exact_mod_cast hb :
    (T.support.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι * d))
  rw [Real.log_pow, Nat.cast_mul] at hlog
  refine (logHeight_projectionPullback_le M hM hT₀ hT).trans ?_
  rw [Real.log_mul hcard.ne' (pow_pos hsource d).ne', Real.log_pow]
  calc
    _ ≤ (d : ℝ) * Height.logHeight (fun ij : ι × σ ↦ M ij.1 ij.2) + T.logHeight +
          totalWeight k * (((Fintype.card ι : ℝ) * d) * Real.log 2 +
            d * Real.log (Fintype.card σ)) := by
      gcongr
    _ = _ := by ring

/-- A common bounded integral projection matrix exists whenever the
nonvanishing of finitely many polynomial certificates implies the desired
projection conditions. For a Chow certificate of a dimension-`r` variety
of degree `D`, the total-degree budget is `(r + 1) * D`. -/
theorem exists_nat_projection_avoiding_certificates {K ρ τ η : Type*}
    [Field K] [CharZero K] [Fintype ρ] [Fintype τ] [Fintype η]
    (C : η → MvPolynomial (ρ × τ) K) (hC : ∀ j, C j ≠ 0)
    (D : η → ℕ) (hD : ∀ j, (C j).totalDegree ≤ D j) :
    ∃ M : ρ → τ → ℕ,
      (∑ ij : ρ × τ, M ij.1 ij.2) ≤ ∑ j, D j ∧
        ∀ j, (C j).eval (fun ij : ρ × τ ↦ (M ij.1 ij.2 : K)) ≠ 0 := by
  classical
  let P := ∏ j, C j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hC j)
  have hdegree : P.totalDegree ≤ ∑ j, D j :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum (fun j _ ↦ hD j))
  obtain ⟨a, ha, hval⟩ := exists_nat_eval_ne_zero_sum_le_totalDegree hP
  refine ⟨fun i j ↦ a (i, j), ha.trans hdegree, fun j hj ↦ hval ?_⟩
  change MvPolynomial.eval (fun ij ↦ (a ij : K)) (∏ j, C j) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

theorem logHeight_nat_projection_le (M : ι → σ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hM : ∀ i j, M i j ≤ N) :
    Height.logHeight (fun ij : ι × σ ↦ (M ij.1 ij.2 : k)) ≤
      totalWeight k * Real.log (N : ℝ) := by
  have hm := Height.mulHeight_natCast_le (K := k) (n := fun ij : ι × σ ↦ M ij.1 ij.2)
    hN (fun ij ↦ hM ij.1 ij.2)
  have hl := Real.log_le_log (Height.mulHeight_pos (fun ij : ι × σ ↦ (M ij.1 ij.2 : k))) hm
  rwa [← Height.logHeight_eq_log_mulHeight, Real.log_pow] at hl

section SchemeCut

open CategoryTheory AlgebraicGeometry

variable {K E α β : Type} [Field K] [Field E] [Algebra K E]

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Gr" => MvPolynomial.homogeneousSubmodule α K
local notation "P" => Proj Gr

open TauCeti TauCeti.AlgebraicGeometry TopologicalSpace Proj HomogeneousLocalization Scheme

noncomputable def projectionEquationZeroIdeal {d : ℕ} (H : MvPolynomial α K)
    (hH : H.IsHomogeneous d) : Scheme.IdealSheafData P :=
  homogeneousSectionZeroIdeal Gr (hL := (polynomialProjectiveTwist K α d).property)
    (⟨H, hH⟩ : Gr d)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine section zero ideal has the complement of the standard
projective basic open as its support. -/
theorem notMem_projectionEquationZeroIdeal_support_iff {d : ℕ}
    (H : MvPolynomial α K) (hH : H.IsHomogeneous d) (hd : 0 < d) (x : P) :
    x ∉ (projectionEquationZeroIdeal H hH).support ↔ x ∈ Proj.basicOpen Gr H := by
  classical
  let I := projectionEquationZeroIdeal H hH
  let B := Proj.basicOpen Gr H
  have hcover := iSup_basicOpen_eq_top Gr (MvPolynomial.X : α → MvPolynomial α K)
    (MvPolynomial.irrelevant_eq_span_X α K).le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
  let U := polynomialStandardChart (K := K) i
  have hXi : (MvPolynomial.X i : MvPolynomial α K) ∈ Gr 1 := isHomogeneous_X K i
  let q := Proj.awayι Gr (MvPolynomial.X i) hXi Nat.one_pos
  let r := Away.isLocalizationElem hXi (show H ∈ Gr d from hH)
  let φ := Proj.awayToSection Gr (MvPolynomial.X i)
  have he : I.ideal U = Ideal.span {φ r} := by
    have h := homogeneousSectionZeroIdeal_ideal_eq_span Gr
      (hL := (polynomialProjectiveTwist K α d).property) (⟨H,hH⟩ : Gr d) hXi
    change I.ideal U = _ at h
    refine h.trans (congrArg (fun t : Away Gr (MvPolynomial.X i) ↦
      Ideal.span (Set.singleton (φ t))) ?_)
    simp [r, Away.isLocalizationElem]
  have hfrom : Spec.map φ ≫ q = U.property.fromSpec := by
    have : IsIso U.val.toSpecΓ := by
      change IsIso U.property.isoSpec.hom
      infer_instance
    apply (cancel_epi U.val.toSpecΓ).mp
    calc
      _ = Proj.basicOpenToSpec Gr (MvPolynomial.X i) ≫ q := (Category.assoc _ _ _).symm
      _ = U.val.ι := by
        rw [← Proj.basicOpenIsoSpec_hom Gr _ hXi Nat.one_pos]
        unfold q Proj.awayι
        rw [Iso.hom_inv_id_assoc]
        rfl
      _ = _ := by rw [IsAffineOpen.toSpecΓ_fromSpec U.property]
  have hpB : U.property.fromSpec ⁻¹ᵁ B = PrimeSpectrum.basicOpen (φ r) := by
    rw [← hfrom, Scheme.Hom.comp_preimage]
    have hqB : q ⁻¹ᵁ B = PrimeSpectrum.basicOpen r :=
      Proj.awayι_preimage_basicOpen Gr hXi Nat.one_pos hH hd
    rw [hqB]
    exact PrimeSpectrum.comap_basicOpen φ.hom r
  have hpO := U.property.fromSpec_preimage_basicOpen (φ r)
  let p := U.property.primeIdealOf ⟨x, hi⟩
  have hfromP : U.property.fromSpec p = x := U.property.fromSpec_primeIdealOf ⟨x, hi⟩
  have hxB : x ∈ Scheme.basicOpen P (φ r) ↔ x ∈ B := by
    rw [← hfromP]
    change p ∈ U.property.fromSpec ⁻¹ᵁ Scheme.basicOpen P (φ r) ↔ p ∈ U.property.fromSpec ⁻¹ᵁ B
    rw [hpO, hpB]
  change x ∉ I.support ↔ x ∈ B
  rw [I.mem_support_iff_of_mem (U := U) hi, he, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff]
  simpa using hxB

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero homogeneous equation of the projection target gives an actual proper
closed cut of the source containing any point whose projected coordinates solve the
equation. The dominance premise uses the homogeneous coordinate ring of the image. -/
theorem exists_proper_closed_projection_cut
    [Fintype α] {Z : Scheme.{0}} (f : Z ⟶ P) (M : β → α → K)
    (hdom : Function.Injective ((Ideal.Quotient.mkₐ K
      (ProjectiveSpectrum.vanishingIdeal (Set.range f : Set (ProjectiveSpectrum Gr))).toIdeal).comp
        (projectionPullback M)))
    (s : Spec (.of E) ⟶ Z) (a : α → E) (ha : a ≠ 0)
    (hCoord : s ≫ f = polynomialProjectivePointOver (k := K) a ha)
    {T : MvPolynomial β K} (hT₀ : T ≠ 0) {d : ℕ} (hT : T.IsHomogeneous d) (hd : 0 < d)
    (hs : aeval (fun i ↦ ∑ j, algebraMap K E (M i j) * a j) T = 0) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ Z), IsClosedImmersion j ∧
      Set.range j = (f ⁻¹' (Proj.basicOpen Gr (projectionPullback M T) : Set P))ᶜ ∧
      Set.range j ≠ Set.univ ∧ s (IsLocalRing.closedPoint E) ∈ Set.range j := by
  let H := projectionPullback M T
  have hH := projectionPullback_homogeneous M hT
  let S : Set Z := (f ⁻¹' (Proj.basicOpen Gr H : Set P))ᶜ
  let I := (projectionEquationZeroIdeal H hH).comap f
  have hr : Set.range I.subschemeι = S := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    ext x
    change f x ∈ (projectionEquationZeroIdeal H hH).support ↔
      f x ∉ Proj.basicOpen Gr H
    simpa only [not_not] using (notMem_projectionEquationZeroIdeal_support_iff H hH hd (f x)).not
  refine ⟨I.subscheme, I.subschemeι, inferInstance, hr, ?_, ?_⟩
  · have hn := projectionPullback_notMem M _ hdom hT₀
    change H ∉ ProjectiveSpectrum.vanishingIdeal (Set.range f : Set (ProjectiveSpectrum Gr)) at hn
    rw [ProjectiveSpectrum.mem_vanishingIdeal] at hn
    intro ht
    apply hn
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ S := hr ▸ (ht.symm ▸ Set.mem_univ x)
    exact Classical.not_not.mp (fun h ↦ hx ((Proj.mem_basicOpen (𝒜 := Gr) (f := H) (f x)).mpr h))
  · rw [hr]
    change (s ≫ f) (IsLocalRing.closedPoint E) ∉ Proj.basicOpen Gr H
    rw [hCoord, polynomialProjectivePointOver_mem_basicOpen_iff _ _ hd hH, projectionPullback_eval]
    exact not_not_intro hs

end SchemeCut

end GonalityDensity

#print axioms GonalityDensity.logHeight_projectionPullback_le
#print axioms GonalityDensity.projectionPullback_notMem

#print axioms GonalityDensity.logHeight_projectionPullback_le_degree
#print axioms GonalityDensity.exists_nat_projection_avoiding_certificates

#print axioms GonalityDensity.logHeight_nat_projection_le
#print axioms GonalityDensity.exists_proper_closed_projection_cut

#print axioms GonalityDensity.notMem_projectionEquationZeroIdeal_support_iff
