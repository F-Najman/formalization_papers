import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic
import TauCeti.RingTheory.DiscreteValuationRing.Monogenic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# Descent of the different from a transverse base change of DVRs
-/

open TauCeti IsLocalRing Polynomial
open scoped nonZeroDivisors TensorProduct

namespace IgusaDifferentDescent

noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section PowerBasis

variable {B C B' C' : Type*} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
  [Algebra B C] [Algebra B B'] [Algebra B' C'] [Algebra C C'] [Algebra B C']
  [IsScalarTower B B' C'] [IsScalarTower B C C'] [Algebra.IsPushout B B' C C']

/-- The power basis obtained by extension of the coefficient ring. -/
private def baseChangePowerBasis (P : PowerBasis B C) : PowerBasis B' C' where
  gen := algebraMap C C' P.gen
  dim := P.dim
  basis := (Algebra.IsPushout.out (R := B) (S := B') (R' := C) (S' := C')).basis P.basis
  basis_eq_pow i := by
    rw [IsBaseChange.basis_apply, PowerBasis.basis_eq_pow]
    exact map_pow (algebraMap C C') _ _

/-- In a monogenic pushout, the monic minimal polynomial is obtained by mapping
the coefficients. This follows by comparing the two power-basis dimensions. -/
private theorem minpoly_baseChangePowerBasis [Nontrivial B] [Nontrivial B']
    (P : PowerBasis B C) :
    minpoly B' (baseChangePowerBasis (B' := B') (C' := C') P).gen = (minpoly B P.gen).map (algebraMap B B') := by
  let Q : PowerBasis B' C' := baseChangePowerBasis P
  change minpoly B' Q.gen = _
  let f := (minpoly B P.gen).map (algebraMap B B')
  have hf : f.Monic := (minpoly.monic P.isIntegral_gen).map _
  have hroot : aeval Q.gen f = 0 := by
    change aeval (algebraMap C C' P.gen) ((minpoly B P.gen).map (algebraMap B B')) = 0
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hdeg : f.degree = Q.dim := by
    rw [degree_eq_natDegree hf.ne_zero]
    change (((minpoly B P.gen).map (algebraMap B B')).natDegree : WithBot ℕ) = _
    rw [(minpoly.monic P.isIntegral_gen).natDegree_map, P.natDegree_minpoly]
    rfl
  change minpoly B' Q.gen = f
  symm
  refine minpoly.unique' B' Q.gen hf hroot ?_
  intro q hq
  by_cases hn : q = 0
  · exact Or.inl hn
  · exact Or.inr fun hz ↦ (Q.dim_le_degree_of_root hn hz).not_gt (hdeg ▸ hq)

end PowerBasis

section Different

variable {B C B' C' : Type*}
  [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
  [IsDomain B] [IsDomain C] [IsDomain B'] [IsDomain C']
  [IsDiscreteValuationRing B] [IsDiscreteValuationRing C]
  [IsDiscreteValuationRing B'] [IsDiscreteValuationRing C']
  [Algebra B C] [Algebra B B'] [Algebra B' C'] [Algebra C C'] [Algebra B C']
  [IsScalarTower B B' C'] [IsScalarTower B C C']
  [FaithfulSMul B C] [FaithfulSMul B' C']

/-- A nonzero evaluated derivative of the integral power-basis polynomial forces the
corresponding fraction-field extension to be separable. -/
private theorem fractionRing_isSeparable_of_powerBasis {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
    [Algebra R S] [FaithfulSMul R S] (P : PowerBasis R S)
    (h : aeval P.gen (derivative (minpoly R P.gen)) ≠ 0) :
    Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
  let K := FractionRing R
  let L := FractionRing S
  let x := algebraMap S L P.gen
  let _ : Module.Finite R S := Module.Finite.of_basis P.basis
  let _ : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  let _ : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
    IsIntegralClosure.isLocalization R K L S
  let _ : FiniteDimensional K L := Module.Finite.of_isLocalization R S R⁰
  have heval : aeval x (derivative (minpoly K x)) =
      algebraMap S L (aeval P.gen (derivative (minpoly R P.gen))) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L P.isIntegral_gen,
      derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hx : IsSeparable K x := by
    apply (Polynomial.separable_iff_derivative_ne_zero
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))).mpr
    intro hz
    rw [hz, map_zero] at heval
    exact h ((IsFractionRing.injective S L) (heval.symm.trans (map_zero _).symm))
  have hK : IntermediateField.adjoin K {x} = ⊤ :=
    TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top P.adjoin_gen_eq_top
  have hsimple := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hx
  rw [hK] at hsimple
  exact ⟨fun z ↦ IntermediateField.isSeparable_of_mem_isSeparable K L
    (L := ⊤) (by trivial : z ∈ (⊤ : IntermediateField K L))⟩

set_option maxHeartbeats 700000 in
/-- For a monogenic extension of DVRs, the relative different commutes with a
base change that is again a finite extension of DVRs with separable fraction fields.
Separability of the original fraction fields follows from that of the base change. -/
private theorem isSeparable_and_map_differentIdeal [Algebra.IsPushout B B' C C']
    [Algebra.IsSeparable (FractionRing B') (FractionRing C')]
    (P : PowerBasis B C) :
    Algebra.IsSeparable (FractionRing B) (FractionRing C) ∧
      (differentIdeal B C).map (algebraMap C C') = differentIdeal B' C' := by
  let Q : PowerBasis B' C' := baseChangePowerBasis P
  let _ : Module.Finite B C := Module.Finite.of_basis P.basis
  let _ : Module.Finite B' C' := Module.Finite.of_basis Q.basis
  let _ : Algebra.IsIntegral B C := Algebra.IsIntegral.of_finite B C
  let _ : Algebra.IsIntegral B' C' := Algebra.IsIntegral.of_finite B' C'
  let _ : FiniteDimensional (FractionRing B) (FractionRing C) :=
    Module.Finite.of_isLocalization B C B⁰
  let _ : FiniteDimensional (FractionRing B') (FractionRing C') :=
    Module.Finite.of_isLocalization B' C' B'⁰
  have heval : aeval Q.gen (derivative (minpoly B' Q.gen)) =
      algebraMap C C' (aeval P.gen (derivative (minpoly B P.gen))) := by
    change aeval (algebraMap C C' P.gen)
        (derivative (minpoly B' (baseChangePowerBasis (B' := B') (C' := C') P).gen)) = _
    rw [minpoly_baseChangePowerBasis, derivative_map, aeval_map_algebraMap,
      aeval_algebraMap_apply]
  have hQ : aeval Q.gen (derivative (minpoly B' Q.gen)) ≠ 0 := by
    let K := FractionRing B'
    let L := FractionRing C'
    let x := algebraMap C' L Q.gen
    have hsx : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
    have H : aeval x (derivative (minpoly K x)) ≠ 0 :=
      hsx.aeval_derivative_ne_zero (minpoly.aeval K x)
    change aeval (algebraMap C' L Q.gen) (derivative
      (minpoly K (algebraMap C' L Q.gen))) ≠ 0 at H
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L Q.isIntegral_gen,
      derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply] at H
    intro hz
    exact H (by rw [hz, map_zero])
  have hP : aeval P.gen (derivative (minpoly B P.gen)) ≠ 0 := by
    intro hz
    rw [heval, hz, map_zero] at hQ
    exact hQ rfl
  let hsep := fractionRing_isSeparable_of_powerBasis P hP
  refine ⟨hsep, ?_⟩
  rw [TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly B
      (FractionRing B) (FractionRing C) C P.gen P.adjoin_gen_eq_top,
    TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly B'
      (FractionRing B') (FractionRing C') C' Q.gen Q.adjoin_gen_eq_top,
    Ideal.map_span, Set.image_singleton, heval]

/-- The different of a monogenic extension commutes with the pushout of the DVRs. -/
theorem differentIdeal_map_of_isPushout [Algebra.IsPushout B B' C C']
    [Algebra.IsSeparable (FractionRing B') (FractionRing C')]
    (P : PowerBasis B C) :
    (differentIdeal B C).map (algebraMap C C') = differentIdeal B' C' :=
  (isSeparable_and_map_differentIdeal P).2

/-- Separability descends for the fraction fields of a finite extension of DVRs
with separable residue field, provided its pushout has separable fraction fields. -/
theorem isSeparable_fractionRing_of_isPushout_of_separable_residue
    [Module.Finite B C] [Algebra.IsSeparable (ResidueField B) (ResidueField C)]
    [Algebra.IsPushout B B' C C']
    [Algebra.IsSeparable (FractionRing B') (FractionRing C')] :
    Algebra.IsSeparable (FractionRing B) (FractionRing C) := by
  obtain ⟨P⟩ := TauCeti.IsDiscreteValuationRing.nonempty_powerBasis (R := B) (S := C)
  exact (isSeparable_and_map_differentIdeal (B' := B') (C' := C') P).1

/-- An unramified faithfully flat extension of the upper DVR reflects the exponent
of the different. -/
theorem differentIdeal_eq_maximalIdeal_pow_of_isPushout [Algebra.IsPushout B B' C C']
    [Algebra.IsSeparable (FractionRing B') (FractionRing C')]
    [Module.FaithfullyFlat C C'] (P : PowerBasis B C)
    (hmax : (maximalIdeal C).map (algebraMap C C') = maximalIdeal C') {d : ℕ}
    (hd : differentIdeal B' C' = maximalIdeal C' ^ d) :
    differentIdeal B C = maximalIdeal C ^ d := by
  apply Ideal.map_injective_of_faithfullyFlat (B := C')
  rw [differentIdeal_map_of_isPushout (B' := B') (C' := C') P, Ideal.map_pow, hmax, hd]

/-- A finite extension of DVRs with separable residue field descends its different
exponent through an unramified faithfully flat pushout. -/
theorem differentIdeal_eq_maximalIdeal_pow_of_separable_residue
    [Module.Finite B C] [Algebra.IsSeparable (ResidueField B) (ResidueField C)]
    [Algebra.IsPushout B B' C C']
    [Algebra.IsSeparable (FractionRing B') (FractionRing C')]
    [Module.FaithfullyFlat C C']
    (hmax : (maximalIdeal C).map (algebraMap C C') = maximalIdeal C') {d : ℕ}
    (hd : differentIdeal B' C' = maximalIdeal C' ^ d) :
    differentIdeal B C = maximalIdeal C ^ d := by
  obtain ⟨P⟩ := TauCeti.IsDiscreteValuationRing.nonempty_powerBasis (R := B) (S := C)
  exact differentIdeal_eq_maximalIdeal_pow_of_isPushout P hmax hd

end Different

section Pushout

variable {B C B' C' : Type*} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
  [Algebra B C] [Algebra B B'] [Algebra B' C'] [Algebra C C'] [Algebra B C']
  [IsScalarTower B B' C'] [IsScalarTower B C C']

/-- A tensor-product ring isomorphism identifying both inclusions supplies the
algebraic pushout instance. -/
theorem isPushout_of_ringEquiv_tensor
    (e : C ⊗[B] B' ≃+* C')
    (hC : ∀ c : C, e (c ⊗ₜ[B] (1 : B')) = algebraMap C C' c)
    (hB' : ∀ b : B', e ((1 : C) ⊗ₜ[B] b) = algebraMap B' C' b) :
    Algebra.IsPushout B B' C C' := by
  let e₀ : B' ⊗[B] C ≃ₐ[B'] C' :=
    { (Algebra.TensorProduct.comm B B' C).toRingEquiv.trans e with
      commutes' := fun b ↦ hB' b }
  exact ⟨IsBaseChange.of_equiv e₀.toLinearEquiv hC⟩

end Pushout

section MaximalIdeal

variable {A C D T : Type*} [CommRing A] [CommRing C] [CommRing D] [CommRing T]
  [IsLocalRing A] [IsLocalRing C] [IsLocalRing D] [IsLocalRing T]
  [Algebra A C] [Algebra A D] [Algebra D T] [Algebra C T] [Algebra A T]
  [IsScalarTower A D T] [IsScalarTower A C T]
  [IsLocalHom (algebraMap A C)] [Algebra.IsPushout A D C T]
  [Module.FaithfullyFlat C T]

/-- If the base change preserves the base maximal ideal and maps surjectively on
the base residue field, the upper maximal ideal also extends to the upper
maximal ideal. This applies to the canonical maximal-ideal completion. -/
theorem map_maximalIdeal_eq_of_having_same_residue
    (hAD : (maximalIdeal A).map (algebraMap A D) = maximalIdeal D)
    (hres : ∀ d : D, ∃ a : A, d - algebraMap A D a ∈ maximalIdeal D) :
    (maximalIdeal C).map (algebraMap C T) = maximalIdeal T := by
  let J := (maximalIdeal C).map (algebraMap C T)
  let q := Ideal.Quotient.mk J
  let f : C →+* (T ⧸ J) := q.comp (algebraMap C T)
  have hmap : (maximalIdeal D).map (algebraMap D T) ≤ J := calc
    _ = (maximalIdeal A).map (algebraMap A T) := by
      rw [← hAD, Ideal.map_map, ← IsScalarTower.algebraMap_eq A D T]
    _ = ((maximalIdeal A).map (algebraMap A C)).map (algebraMap C T) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A C T]
    _ ≤ J := Ideal.map_mono (IsLocalRing.map_maximalIdeal_le (algebraMap A C))
  have hlift (d : D) : ∃ a : A, q (algebraMap D T d) =
      q (algebraMap C T (algebraMap A C a)) := by
    obtain ⟨a, ha⟩ := hres d
    have hz : q (algebraMap D T (d - algebraMap A D a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmap (Ideal.mem_map_of_mem _ ha))
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply A D T,
      IsScalarTower.algebraMap_apply A C T] at hz
    exact ⟨a, sub_eq_zero.mp hz⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ∃ c : C, q (algebraMap C T c) = q t
    refine (Algebra.IsPushout.out (R := A) (S := D) (R' := C) (S' := T)).inductionOn t
      (fun c ↦ ⟨c, rfl⟩) ?_ ?_
    · intro d t ht
      obtain ⟨a, ha⟩ := hlift d
      obtain ⟨c, hc⟩ := ht
      exact ⟨algebraMap A C a * c, by
        rw [Algebra.smul_def, map_mul, map_mul, map_mul, ← ha, hc]⟩
    · intro t₁ t₂ ht₁ ht₂
      obtain ⟨c₁, hc₁⟩ := ht₁
      obtain ⟨c₂, hc₂⟩ := ht₂
      exact ⟨c₁ + c₂, by rw [map_add, map_add, map_add, hc₁, hc₂]⟩
  have hJ : J ≠ ⊤ := by
    intro h
    apply (maximalIdeal.isMaximal C).ne_top
    apply Ideal.map_injective_of_faithfullyFlat (B := T)
    exact h.trans (Ideal.map_top (algebraMap C T)).symm
  let _ : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let f' : ResidueField C →+* (T ⧸ J) :=
    Ideal.Quotient.lift (maximalIdeal C) f (fun c hc ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hc))
  have hf' : Function.Surjective f' := by
    intro z
    obtain ⟨c, rfl⟩ := hf z
    exact ⟨residue C c, rfl⟩
  let e := RingEquiv.ofBijective f' ⟨f'.injective, hf'⟩
  exact IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField J
    (e.symm.toMulEquiv.isField (Field.toIsField (ResidueField C))))

end MaximalIdeal

/-- Completion of a Noetherian local base preserves the maximal ideal of the
faithfully flat scalar extension of a local algebra. -/
theorem map_maximalIdeal_eq_of_completion
    {A C T : Type*} [CommRing A] [CommRing C] [CommRing T]
    [IsLocalRing A] [IsLocalRing C] [IsLocalRing T] [IsNoetherianRing A]
    [Algebra A C] [Algebra (AdicCompletion (maximalIdeal A) A) T] [Algebra C T] [Algebra A T]
    [IsScalarTower A (AdicCompletion (maximalIdeal A) A) T] [IsScalarTower A C T]
    [IsLocalHom (algebraMap A C)]
    [Algebra.IsPushout A (AdicCompletion (maximalIdeal A) A) C T]
    [Module.FaithfullyFlat C T] :
    (maximalIdeal C).map (algebraMap C T) = maximalIdeal T := by
  let D := AdicCompletion (maximalIdeal A) A
  apply map_maximalIdeal_eq_of_having_same_residue (A := A) (D := D)
  · exact AdicCompletion.maximalIdeal_eq_map.symm
  · intro d
    obtain ⟨x, hx⟩ := (AdicCompletion.residueField_map_bijective A).2 (residue D d)
    obtain ⟨a, rfl⟩ := residue_surjective (R := A) x
    refine ⟨a, (residue_eq_zero_iff _).1 ?_⟩
    rw [ResidueField.map_residue] at hx
    rw [map_sub, hx, sub_self]

#print axioms differentIdeal_map_of_isPushout
#print axioms isSeparable_fractionRing_of_isPushout_of_separable_residue
#print axioms map_maximalIdeal_eq_of_completion
#print axioms differentIdeal_eq_maximalIdeal_pow_of_separable_residue

end

end IgusaDifferentDescent
