import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.AdicCompletion.Extended
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # Finite free completion of an affine deformation -/

namespace GonalityDensity

open scoped Polynomial Pointwise
open Polynomial

private theorem mem_principal_pow_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (t : R) (n : ℕ) {z : M} :
    z ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule R M) ↔ ∃ y : M, t ^ n • y = z := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- A map inducing an isomorphism modulo a parameter induces an isomorphism on
completions when multiplication by the parameter is injective on the target. -/
theorem adicCompletion_map_bijective_of_parameter {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (t : R) (f : M →ₗ[R] N)
    (hreg : Function.Injective fun z : N ↦ t • z)
    (hsurj : Function.Surjective
      ((Ideal.span {t} • ⊤ : Submodule R N).mkQ ∘ₗ f))
    (hstrict : ∀ x : M, (∃ y : N, t • y = f x) → ∃ y : M, t • y = x) :
    Function.Bijective (AdicCompletion.map (Ideal.span {t}) f) := by
  refine AdicCompletion.map_bijective_iff.mpr ⟨hsurj, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy⟩ := (mem_principal_pow_smul_top t (n+1)).mp (Submodule.mem_comap.mp hx)
    rw [pow_succ', mul_smul] at hy
    obtain ⟨z, rfl⟩ := hstrict x ⟨t ^ n • y, hy⟩
    have hz : t ^ n • y = f z := hreg (by simpa only [map_smul] using hy)
    obtain ⟨u, hu⟩ := (mem_principal_pow_smul_top t n).mp
      (ih (Submodule.mem_comap.mpr ((mem_principal_pow_smul_top t n).mpr ⟨y, hz⟩)))
    exact (mem_principal_pow_smul_top t (n+1)).mpr ⟨u, by rw [pow_succ', mul_smul, hu]⟩

/-- The extension of the parameter ideal to an affine algebra. -/
noncomputable abbrev deformationFibreIdeal (k B : Type*) [CommRing k] [CommRing B] [Algebra k[X] B] : Ideal B :=
  (Ideal.span {(X : k[X])}).map (algebraMap k[X] B)

set_option maxHeartbeats 1000000 in
/-- Lift a basis of the special fibre to a basis of the module completion over the
completed parameter ring. -/
theorem adicCompletion_basis_of_specialFibre {k B ι : Type*} [Field k] [CommRing B]
    [Algebra k[X] B] [Algebra k B] [IsScalarTower k k[X] B] [Fintype ι]
    (b : Module.Basis ι k (B ⧸ deformationFibreIdeal k B))
    (lift : ι → B) (hlift : ∀ i, Ideal.Quotient.mk _ (lift i) = b i)
    (hreg : Function.Injective fun z : B ↦ (X : k[X]) • z) :
    let I := Ideal.span {(X : k[X])}
    ∃ b' : Module.Basis ι (AdicCompletion I k[X]) (AdicCompletion I B),
      ∀ i, b' i = AdicCompletion.of I B (lift i) := by
  classical
  intro I
  let J := deformationFibreIdeal k B
  let f := Fintype.linearCombination k[X] lift
  let q := Ideal.Quotient.mk J
  have hqX : q (algebraMap k[X] B X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
  have hcoeff (p : k[X]) :
      q (algebraMap k[X] B p) = algebraMap k (B ⧸ J) (p.coeff 0) := by
    induction p using Polynomial.induction_on' with
    | add a c ha hc => simp [map_add, ha, hc]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hqX, C_mul_X_pow_eq_monomial, coeff_monomial]
      cases n with
      | zero =>
        simp only [pow_zero, mul_one, Finsupp.single_eq_same]
        rw [show Polynomial.C a = algebraMap k k[X] a from rfl,
          ← IsScalarTower.algebraMap_apply k k[X] B]
        rfl
      | succ n => simp
  have hformula (z : ι → k[X]) :
      q (f z) = ∑ i, (z i).coeff 0 • b i := by
    rw [Fintype.linearCombination_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, map_mul, hcoeff, hlift, Algebra.smul_def]
  have hsum (z : ι → k) : ∑ i, z i • b i = b.equivFun.symm z :=
    (b.equivFun_symm_apply z).symm
  have hsurj : Function.Surjective ((I • ⊤ : Submodule k[X] B).mkQ ∘ₗ f) := by
    intro v
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ v
    let a := b.equivFun (q y)
    refine ⟨fun i ↦ C (a i), ?_⟩
    have heq : q (f (fun i ↦ C (a i))) = q y := by
      simp only [hformula, coeff_C_zero, hsum, a, LinearEquiv.symm_apply_apply]
    change Submodule.Quotient.mk (f _) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map]
    exact Ideal.Quotient.eq.mp heq
  have hstrict (z : ι → k[X]) (hz : ∃ y : B, (X : k[X]) • y = f z) :
      ∃ z' : ι → k[X], (X : k[X]) • z' = z := by
    obtain ⟨y, hy⟩ := hz
    have heq : q (f z) = 0 := by rw [← hy, Algebra.smul_def, map_mul, hqX, zero_mul]
    rw [hformula, hsum] at heq
    have hx : (fun i ↦ (z i).coeff 0) = 0 := b.equivFun.symm.injective (by simpa using heq)
    have hdiv (i : ι) : (X : k[X]) ∣ z i := by
      have hi := congrFun hx i
      simpa only [pow_one] using (X_pow_dvd_iff.mpr (fun n hn ↦ by
        have hn' : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
        simpa [hn'] using hi) : (X : k[X]) ^ 1 ∣ z i)
    choose z' hz' using hdiv
    exact ⟨z', funext fun i ↦ (hz' i).symm⟩
  have hf := adicCompletion_map_bijective_of_parameter X f hreg hsurj hstrict
  let ep := AdicCompletion.piEquivOfFintype I (fun _ : ι ↦ k[X])
  let ef := LinearEquiv.ofBijective (AdicCompletion.map I f) hf
  let b' := (Pi.basisFun (AdicCompletion I k[X]) ι).map (ep.symm.trans ef)
  refine ⟨b', fun i ↦ ?_⟩
  have hsingle : ep (AdicCompletion.of I (ι → k[X]) (Pi.single i 1)) = Pi.single i 1 := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    funext j
    simp only [AdicCompletion.pi, LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply]
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same]
      rfl
    · simp [Pi.single_eq_of_ne h]
  change ef (ep.symm ((Pi.basisFun (AdicCompletion I k[X]) ι) i)) = _
  rw [Pi.basisFun_apply, ← hsingle, LinearEquiv.symm_apply_apply]
  change AdicCompletion.map I f (AdicCompletion.of I _ (Pi.single i 1)) = _
  rw [AdicCompletion.map_of, Fintype.linearCombination_apply_single, one_smul]

section Algebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)

local notation "J" => I.map (algebraMap R B)
local notation "Rhat" => AdicCompletion I R
local notation "Bhat" => AdicCompletion J B

/-- The parameter completion acts on the ring completion of the affine algebra. -/
noncomputable def deformationCompletionMap : Rhat →ₐ[R] Bhat :=
  AdicCompletion.mapₐ (Algebra.ofId R B)
    (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem (algebraMap R B) hx))

/-- The natural algebra structure on the completed affine algebra. -/
noncomputable instance deformationCompletionAlgebra : Algebra Rhat Bhat :=
  (deformationCompletionMap (B := B) I).toRingHom.toAlgebra

instance deformationCompletionIsScalarTower : IsScalarTower R Rhat Bhat :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((deformationCompletionMap (B := B) I).commutes r).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The module and ring completions of an algebra have the same completed-base linear
structure. -/
noncomputable def deformationCompletionLinearEquiv :
    AdicCompletion I B ≃ₗ[Rhat] Bhat := by
  let e := AdicCompletion.mapAlgebraMapLinearEquiv I B B
  refine { toAddEquiv := e.toAddEquiv, map_smul' := fun r x ↦ ?_ }
  apply AdicCompletion.ext
  intro n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (r.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have he (y : AdicCompletion I B) (c : B) (hy : y.val n = Submodule.Quotient.mk c) :
      (e y).val n = Submodule.Quotient.mk c := by
    dsimp only [e]
    rw [AdicCompletion.val_mapAlgebraMapLinearEquiv, hy, Submodule.quotEquivOfEqRestrictScalars_mk]
  have hleft : (e (r • x)).val n = Submodule.Quotient.mk (a • b) := by
    apply he
    rw [AdicCompletion.smul_eval, ← ha, ← hb]
    rfl
  change (e (r • x)).val n = (deformationCompletionMap (B := B) I r * e x).val n
  rw [hleft, AdicCompletion.val_mul, he x b hb.symm]
  have h₁ : (deformationCompletionMap (B := B) I r).val n =
      Submodule.Quotient.mk (algebraMap R B a) := by
    unfold deformationCompletionMap
    rw [← AdicCompletion.mapAlgebraMapLinearEquiv_map_algebraLinearMap]
    apply he
    rw [AdicCompletion.map_val_apply, ← ha, LinearMap.reduceModIdeal_apply]
    rfl
  rw [h₁]
  change Ideal.Quotient.mk _ (a • b) = Ideal.Quotient.mk _ (algebraMap R B a) * Ideal.Quotient.mk _ b
  have hab : a • b = algebraMap R B a * b := Algebra.smul_def a b
  rw [hab]
  exact (Ideal.Quotient.mk _).map_mul _ _

@[simp] theorem deformationCompletionLinearEquiv_of (x : B) :
    deformationCompletionLinearEquiv (B := B) I (AdicCompletion.of I B x) =
      AdicCompletion.of J B x := by
  change AdicCompletion.mapAlgebraMapLinearEquiv I B B (AdicCompletion.of I B x) = _
  exact AdicCompletion.mapAlgebraMapLinearEquiv_of I B B x

/-- The natural map from the affine algebra to its completion. -/
noncomputable def deformationCompletionOf : B →ₐ[R] Bhat :=
  (Algebra.ofId B Bhat).restrictScalars R

end Algebra

open scoped TensorProduct

/-- Scalar extension of the affine algebra maps to scalar extension of its completion. -/
noncomputable def deformationBaseChangeMap {R B S : Type*}
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] (I : Ideal R)
    [Algebra R S] [Algebra (AdicCompletion I R) S] [IsScalarTower R (AdicCompletion I R) S] :
    S ⊗[R] B →ₐ[S] S ⊗[AdicCompletion I R] AdicCompletion (I.map (algebraMap R B)) B :=
  AlgHom.liftEquiv R S B _ ((Algebra.TensorProduct.includeRight.restrictScalars R).comp
    (deformationCompletionOf I))

@[simp] theorem deformationBaseChangeMap_one_tmul {R B S : Type*}
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] (I : Ideal R)
    [Algebra R S] [Algebra (AdicCompletion I R) S] [IsScalarTower R (AdicCompletion I R) S] (x : B) :
    deformationBaseChangeMap I ((1 : S) ⊗ₜ[R] x) =
      (1 : S) ⊗ₜ[AdicCompletion I R] deformationCompletionOf I x := by
  simp [deformationBaseChangeMap]

/-- The basis of the completion of the affine algebra consists of the lifted special-fibre
basis elements. It gives finiteness and freeness over the completed parameter ring. -/
theorem deformationCompletion_basis {k B ι : Type*} [Field k] [CommRing B]
    [Algebra k[X] B] [Algebra k B] [IsScalarTower k k[X] B] [Fintype ι]
    (b : Module.Basis ι k (B ⧸ deformationFibreIdeal k B))
    (lift : ι → B) (hlift : ∀ i, Ideal.Quotient.mk _ (lift i) = b i)
    (hreg : Function.Injective fun z : B ↦ (X : k[X]) • z) :
    let I := Ideal.span {(X : k[X])}
    ∃ b' : Module.Basis ι (AdicCompletion I k[X]) (AdicCompletion (deformationFibreIdeal k B) B),
      ∀ i, b' i = deformationCompletionOf I (lift i) := by
  intro I
  obtain ⟨b', hb'⟩ := adicCompletion_basis_of_specialFibre b lift hlift hreg
  refine ⟨b'.map (deformationCompletionLinearEquiv I), fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, hb', deformationCompletionLinearEquiv_of]
  rfl

/-- After scalar extension, the affine algebra surjects onto the completed model
when the completed model has a basis lifted from the affine algebra. -/
theorem deformationBaseChangeMap_surjective {R B S ι : Type*}
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] (I : Ideal R)
    [Algebra R S] [Algebra (AdicCompletion I R) S] [IsScalarTower R (AdicCompletion I R) S]
    (b : Module.Basis ι (AdicCompletion I R) (AdicCompletion (I.map (algebraMap R B)) B))
    (lift : ι → B) (hlift : ∀ i, b i = deformationCompletionOf I (lift i)) :
    Function.Surjective (deformationBaseChangeMap (S := S) (B := B) I) := by
  let f := deformationBaseChangeMap (S := S) (B := B) I
  apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
  rw [eq_top_iff, ← (b.baseChange S).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨(1 : S) ⊗ₜ[R] lift i, by simp [f, Module.Basis.baseChange_apply, hlift]⟩


section SpecialFibre

variable (k : Type*) [Field k]
local notation "ParamIdeal" => Ideal.span {(X : k[X])}
local notation "Rhat" => AdicCompletion ParamIdeal k[X]

private noncomputable def polynomialParameterReduction : (k[X] ⧸ ParamIdeal) →ₐ[k] k :=
  Ideal.Quotient.liftₐ ParamIdeal (Polynomial.aeval (0 : k)) (fun p hp ↦ by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, ← coeff_zero_eq_eval_zero]
    exact X_dvd_iff.mp (Ideal.mem_span_singleton.mp hp))

private noncomputable def parameterToOneVariable : k[X] ≃ₐ[k] MvPolynomial Unit k :=
  (MvPolynomial.uniqueAlgEquiv k Unit).symm

private theorem parameterToOneVariable_X :
    parameterToOneVariable k X = MvPolynomial.X () := by
  change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

private theorem parameterToOneVariable_ideal :
    (ParamIdeal).map (parameterToOneVariable k) = MvPolynomial.idealOfVars Unit k := by
  rw [Ideal.map_span, Set.image_singleton, parameterToOneVariable_X]
  congr 1
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨i, hi⟩ ↦ by cases i; exact hi.symm⟩

/-- Identify the completed parameter ring with the formal power series ring. -/
noncomputable def deformationParameterPowerSeriesEquiv : Rhat ≃+* PowerSeries k :=
  (AdicCompletion.congrₐ (parameterToOneVariable k) (parameterToOneVariable_ideal k)).toRingEquiv.trans
    (MvPowerSeries.toAdicCompletionAlgEquiv Unit k).symm.toRingEquiv

instance deformationParameterIsDomain : IsDomain Rhat :=
  (deformationParameterPowerSeriesEquiv k).injective.isDomain (deformationParameterPowerSeriesEquiv k)

@[simp] theorem deformationParameterPowerSeriesEquiv_X :
    deformationParameterPowerSeriesEquiv k (AdicCompletion.of ParamIdeal k[X] X) = PowerSeries.X := by
  apply (MvPowerSeries.toAdicCompletionAlgEquiv Unit k).injective
  change (MvPowerSeries.toAdicCompletionAlgEquiv Unit k)
    ((MvPowerSeries.toAdicCompletionAlgEquiv Unit k).symm
      ((AdicCompletion.congrₐ (parameterToOneVariable k) (parameterToOneVariable_ideal k))
        (AdicCompletion.of ParamIdeal k[X] X))) = _
  rw [AlgEquiv.apply_symm_apply, AdicCompletion.congrₐ_of, parameterToOneVariable_X,
    MvPowerSeries.toAdicCompletionAlgEquiv_apply, PowerSeries.X_apply, ← MvPolynomial.coe_X,
    MvPowerSeries.toAdicCompletion_coe]

theorem deformationParameter_ne_zero : AdicCompletion.of ParamIdeal k[X] X ≠ 0 := by
  intro h
  have he := congrArg (deformationParameterPowerSeriesEquiv k) h
  rw [map_zero, deformationParameterPowerSeriesEquiv_X] at he
  exact PowerSeries.X_ne_zero he

/-- The parameter polynomial ring embeds into its completion. -/
theorem deformationParameter_algebraMap_injective :
    Function.Injective (algebraMap k[X] Rhat) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  have h := congrArg (AdicCompletion.evalₐ ParamIdeal (p.natDegree + 1)) hp
  change AdicCompletion.evalₐ ParamIdeal (p.natDegree + 1)
    (AdicCompletion.of ParamIdeal k[X] p) = AdicCompletion.evalₐ ParamIdeal (p.natDegree + 1) 0 at h
  rw [AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  exact Polynomial.leadingCoeff_ne_zero.mpr hn
    (Polynomial.X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _))

/-- Evaluation at zero on the completed parameter ring. -/
noncomputable def deformationParameterReduction : Rhat →ₐ[k] k :=
  (polynomialParameterReduction k).comp
    ((AdicCompletion.evalOneₐ ParamIdeal).restrictScalars k)

noncomputable instance deformationParameterResidueAlgebra : Algebra Rhat k :=
  (deformationParameterReduction k).toRingHom.toAlgebra

@[simp] theorem deformationParameterReduction_of (p : k[X]) :
    deformationParameterReduction k (AdicCompletion.of ParamIdeal k[X] p) = p.eval 0 := by
  rfl

variable {B : Type*} [CommRing B] [Algebra k[X] B] [Algebra k B] [IsScalarTower k k[X] B]
local notation "J" => deformationFibreIdeal k B
local notation "Bhat" => AdicCompletion J B

noncomputable local instance : Algebra Rhat (B ⧸ J) :=
  ((algebraMap k (B ⧸ J)).comp (deformationParameterReduction k).toRingHom).toAlgebra

private noncomputable def specialFibreEval : Bhat →ₐ[Rhat] (B ⧸ J) := by
  refine ⟨(AdicCompletion.evalOneₐ J).toRingHom, fun x ↦ ?_⟩
  change AdicCompletion.evalOneₐ J (deformationCompletionMap (B := B) ParamIdeal x) =
    algebraMap k (B ⧸ J) (deformationParameterReduction k x)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ ParamIdeal x)
  have he (y : Rhat) :
      AdicCompletion.evalOneₐ J (deformationCompletionMap (B := B) ParamIdeal y) =
        Ideal.quotientMap (I := ParamIdeal) J (algebraMap k[X] B) (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ hx)) (AdicCompletion.evalOneₐ ParamIdeal y) := by
    simp only [AdicCompletion.evalOneₐ, deformationCompletionMap, AlgHom.comp_apply,
      AdicCompletion.evalₐ_mapₐ]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ ParamIdeal 1 y)
    rw [← hz]
    rfl
  have hp' : AdicCompletion.evalOneₐ ParamIdeal x =
      AdicCompletion.evalOneₐ ParamIdeal (AdicCompletion.of ParamIdeal k[X] p) := by
    simpa using hp.symm
  have hr : deformationParameterReduction k x = p.eval 0 := by
    rw [← deformationParameterReduction_of]
    exact congrArg (polynomialParameterReduction k) hp'
  rw [hr, he, ← hp]
  change Ideal.Quotient.mk J (algebraMap k[X] B p) =
    Ideal.Quotient.mk J (algebraMap k B (p.eval 0))
  rw [← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hdiv : (X : k[X]) ∣ p - Polynomial.C (p.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  have hmem : p - Polynomial.C (p.eval 0) ∈ (Ideal.span {(X : k[X])}) :=
    Ideal.mem_span_singleton.mpr hdiv
  have hmap := Ideal.mem_map_of_mem (algebraMap k[X] B) hmem
  simpa only [map_sub, show ∀ a : k, Polynomial.C a = algebraMap k k[X] a from fun _ ↦ rfl,
    ← IsScalarTower.algebraMap_apply k k[X] B] using hmap

/-- The special fibre of the completed model agrees with the original special fibre, with
the comparison sending each element lifted from the affine algebra to its original class. -/
theorem deformationCompletion_specialFibre {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (B ⧸ J))
    (b' : Module.Basis ι Rhat Bhat) :
    ∃ e : k ⊗[Rhat] Bhat ≃ₐ[k] B ⧸ J,
      ∀ x : B, e ((1 : k) ⊗ₜ[Rhat] deformationCompletionOf ParamIdeal x) = Ideal.Quotient.mk J x := by
  let : IsScalarTower Rhat k (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := AlgHom.liftEquiv Rhat k Bhat (B ⧸ J) (specialFibreEval k (B := B))
  have happ (x : B) : f ((1 : k) ⊗ₜ[Rhat] deformationCompletionOf ParamIdeal x) =
      Ideal.Quotient.mk J x := by
    dsimp only [f]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact AdicCompletion.evalOneₐ_of J x
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, happ x⟩
  let : Module.Finite k (k ⊗[Rhat] Bhat) := Module.Finite.of_basis (b'.baseChange k)
  let : Module.Finite k (B ⧸ J) := Module.Finite.of_basis b
  have hdim : Module.finrank k (k ⊗[Rhat] Bhat) = Module.finrank k (B ⧸ J) := by
    rw [Module.finrank_eq_card_basis (b'.baseChange k), Module.finrank_eq_card_basis b]
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩, happ⟩

/-- A finite special fibre and an injective parameter action give a finite free
completion, with a basis lifted from the original affine algebra and a compatible
special-fibre identification. -/
theorem deformationCompletion_of_finite_specialFibre [Module.Finite k (B ⧸ J)]
    (hreg : Function.Injective fun z : B ↦ (X : k[X]) • z) :
    ∃ (b' : Module.Basis (Fin (Module.finrank k (B ⧸ J))) Rhat Bhat)
      (lift : Fin (Module.finrank k (B ⧸ J)) → B)
      (e : k ⊗[Rhat] Bhat ≃ₐ[k] B ⧸ J),
      (∀ i, b' i = deformationCompletionOf ParamIdeal (lift i)) ∧
        ∀ x : B, e ((1 : k) ⊗ₜ[Rhat] deformationCompletionOf ParamIdeal x) = Ideal.Quotient.mk J x := by
  let b := Module.finBasis k (B ⧸ J)
  choose lift hlift using fun i ↦ Ideal.Quotient.mk_surjective (b i)
  obtain ⟨b', hb'⟩ := deformationCompletion_basis b lift hlift hreg
  obtain ⟨e, he⟩ := deformationCompletion_specialFibre k b b'
  exact ⟨b', lift, e, hb', he⟩

end SpecialFibre

end GonalityDensity

#print axioms GonalityDensity.deformationCompletion_of_finite_specialFibre
#print axioms GonalityDensity.deformationBaseChangeMap_surjective
#print axioms GonalityDensity.deformationParameter_algebraMap_injective
