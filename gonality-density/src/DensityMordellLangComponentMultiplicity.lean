import TauCeti.LinearAlgebra.Charpoly.Lsmul
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RingTheory.Length.Localization
import TauCeti.NumberTheory.Height.Polynomial.Factor

/-! # The multiplicity of a selected finite-slice component in a characteristic polynomial -/

namespace GonalityDensity

open Module Polynomial IsLocalRing

/-- On a finite module over a finite local algebra, multiplication has the
residue-field characteristic polynomial once for each composition factor. -/
theorem local_charpoly_eq_residue_pow_length (k B : Type*) [Field k] [CommRing B]
    [IsLocalRing B] [Algebra k B] [Module.Finite k B]
    (M : Type*) [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]
    [Module.Finite k M] (a : B) :
    (Algebra.lsmul k k M a).charpoly =
      (Algebra.lsmul k k (ResidueField B) a).charpoly ^ (Module.length B M).toNat := by
  classical
  have : IsNoetherian B M := isNoetherian_of_tower k inferInstance
  have : IsArtinian B M := isArtinian_of_tower k inferInstance
  obtain ⟨s, hs₀, hs₁⟩ := isFiniteLength_iff_exists_compositionSeries.mp
    (Module.length_ne_top_iff.mp (Module.length_ne_top (R := B) (M := M)))
  let H := (Algebra.lsmul k k (ResidueField B) a).charpoly
  have hstep {p q : Submodule B M} (h : p ⋖ q) :
      (Algebra.lsmul k k q a).charpoly = (Algebra.lsmul k k p a).charpoly * H := by
    let f : p →ₗ[B] q := Submodule.inclusion h.le
    have hs : IsSimpleModule B (q ⧸ f.range) := by
      rwa [Submodule.range_inclusion, ← covBy_iff_quot_is_simple h.le]
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    rw [eq_maximalIdeal hm] at e
    have ef := LinearEquiv.ofInjective f (Submodule.inclusion_injective _)
    rw [f.range.charpoly_lsmul_eq_mul_quotient, ← ef.charpoly_lsmul_eq a, e.charpoly_lsmul_eq a]
    rfl
  have hchain (i : Fin (s.length + 1)) :
      (Algebra.lsmul k k (s i) a).charpoly = H ^ i.val := by
    induction i using Fin.induction with
    | zero =>
      rw [← RelSeries.head, hs₀]
      rw [Subsingleton.elim (Algebra.lsmul k k (⊥ : Submodule B M) a) 0, LinearMap.charpoly_zero]
      simp [Module.finrank_eq_zero_of_subsingleton]
    | succ i ih => simpa [pow_succ, ih] using hstep (s.step i)
  have last := hchain (Fin.last s.length)
  rw [← RelSeries.last, hs₁, (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M).charpoly_lsmul_eq] at last
  simpa only [← Module.length_compositionSeries s hs₀ hs₁, ENat.toNat_natCast, H, Fin.val_last] using last

/-- A chosen maximal ideal of a finite algebra contributes its residue
characteristic polynomial raised to its full local intersection length. -/
theorem residue_charpoly_pow_localLength_dvd (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Module.Finite k A] (p : Ideal A) [p.IsMaximal] (a : A) :
    (Algebra.lsmul k k (A ⧸ p) a).charpoly ^
        (Module.length (Localization.AtPrime p) (Localization.AtPrime p)).toNat ∣
      (Algebra.lsmul k k A a).charpoly := by
  let L := Localization.AtPrime p
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hsurj := IsArtinianRing.localization_surjective p.primeCompl L
  let f : A →ₗ[A] L := Algebra.linearMap A L
  have : Module.Finite k L := Module.Finite.of_surjective (f.restrictScalars k) hsurj
  let E := f.quotKerEquivOfSurjective hsurj
  have hdiv : (Algebra.lsmul k k L a).charpoly ∣ (Algebra.lsmul k k A a).charpoly := by
    rw [f.ker.charpoly_lsmul_eq_mul_quotient, E.charpoly_lsmul_eq a]
    exact dvd_mul_left _ _
  let a' := algebraMap A L a
  have hact : Algebra.lsmul k k L a = Algebra.lsmul k k L a' := by
    ext x
    exact Algebra.smul_def a x
  have hres : Algebra.lsmul k k (ResidueField L) a' = Algebra.lsmul k k (ResidueField L) a := by
    ext x
    exact IsScalarTower.algebraMap_smul L a x
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ p) p.ResidueField)
    p.bijective_algebraMap_quotient_residueField
  rw [hact, local_charpoly_eq_residue_pow_length k L L a', hres] at hdiv
  rw [e.toLinearEquiv.charpoly_lsmul_eq (k := k) a]
  exact hdiv

/-- Extract a factor with multiplicity from the logarithmic Gelfond bound,
paying the degree error only once for the entire product. -/
theorem multiplicity_mul_logHeight_le_of_pow_dvd {k : Type*} [Field k] [NumberField k]
    (F H : k[X]) (e : ℕ) (hF : F ≠ 0) (hH : H ≠ 0) (hdiv : F ^ e ∣ H) :
    e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k * H.natDegree * Real.log 2 := by
  obtain ⟨G, hG⟩ := hdiv
  have hnG : G ≠ 0 := fun h ↦ hH (by rw [hG, h, mul_zero])
  let factors : Option (Fin e) → k[X] := fun i ↦ i.elim G (fun _ ↦ F)
  have hn (i) : factors i ≠ 0 := by cases i <;> assumption
  have hprod : ∏ i, factors i = H := by
    rw [Fintype.prod_option]
    simp [factors, hG, mul_comm]
  have h := Polynomial.sum_logHeight_le_logHeight_prod_add Finset.univ factors (fun i _ ↦ hn i)
  rw [hprod, Fintype.sum_option] at h
  simp only [factors, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  linarith [G.logHeight_nonneg]

/-- On a finite affine slice over a number field the actual local
intersection length weights both the residue degree and the coefficient
height of each projected residue characteristic polynomial. -/
theorem finiteSlice_component_degree_height (k R : Type*) [Field k] [NumberField k]
    [CommRing R] [Algebra k R] (J : Ideal R) [Module.Finite k (R ⧸ J)]
    (q : Ideal (R ⧸ J)) [q.IsMaximal] (a : R) :
    let A := R ⧸ J
    let p := q.comap (Ideal.Quotient.mk J)
    let L := Localization.AtPrime p
    let e := (Module.length L (L ⧸ J.map (algebraMap R L))).toNat
    let x := Ideal.Quotient.mk J a
    let F := (Algebra.lsmul k k (A ⧸ q) x).charpoly
    let H := (Algebra.lsmul k k A x).charpoly
    F ^ e ∣ H ∧ e * Module.finrank k (A ⧸ q) ≤ Module.finrank k A ∧
      e * F.logHeight ≤ H.logHeight + Module.finrank ℚ k * Module.finrank k A * Real.log 2 := by
  intro A p L e x F H
  have hdiv := residue_charpoly_pow_localLength_dvd k A q x
  rw [Ideal.length_localization_quotient J q] at hdiv
  have hF : F ≠ 0 := LinearMap.charpoly_monic _ |>.ne_zero
  have hH : H ≠ 0 := LinearMap.charpoly_monic _ |>.ne_zero
  refine ⟨hdiv, ?_, ?_⟩
  · have h := Polynomial.natDegree_le_of_dvd hdiv hH
    simpa only [Polynomial.natDegree_pow, LinearMap.charpoly_natDegree] using h
  · simpa only [H, LinearMap.charpoly_natDegree] using
      multiplicity_mul_logHeight_le_of_pow_dvd F H e hF hH hdiv

end GonalityDensity

#print axioms GonalityDensity.local_charpoly_eq_residue_pow_length
#print axioms GonalityDensity.residue_charpoly_pow_localLength_dvd

#print axioms GonalityDensity.finiteSlice_component_degree_height
