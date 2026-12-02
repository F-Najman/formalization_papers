import Theorem12OpenSpecializationConstantDescent
import Theorem12OpenSpecializationTransport
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField

/-! # Gonality and algebraic base change of geometrically integral schemes -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Theorem12.OpenSpecialization

noncomputable section

universe u

section Semilinear

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]

/-- Isomorphic integral schemes over isomorphic coefficient fields have the same gonality. -/
theorem gonality_eq_of_scheme_iso_over_fieldEquiv (σ : k ≃+* K) (e : Y ≅ X)
    (he : e.hom ≫ (X ↘ Spec (.of k)) =
      (Y ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    gonality k X.functionField = gonality K Y.functionField := by
  have h : Spec.map e.hom.functionFieldMap ≫ Spec.algebraMap k X.functionField =
      Spec.algebraMap K Y.functionField ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
    unfold Spec.algebraMap
    rw [← X.fromSpecStalk_genericPoint_comp_over k, ← Y.fromSpecStalk_genericPoint_comp_over K,
      ← Category.assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, he,
      ← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  refine gonality_eq_of_equiv_equiv σ e.hom.functionFieldEquiv (RingHom.ext fun c ↦ ?_)
  change e.hom.functionFieldEquiv (algebraMap k X.functionField c) =
    algebraMap K Y.functionField (σ c)
  rw [Scheme.Hom.functionFieldEquiv_apply]
  exact congrArg (fun t : CommRingCat.of k ⟶ Y.functionField ↦ t c) h

end Semilinear

section Fibres

variable {k K : Type u} [Field k] [Field K] {X S : Scheme.{u}} (f : X ⟶ S)
  (a : Spec (.of k) ⟶ S) (b : Spec (.of K) ⟶ S)
  [IsIntegral (pullback f a)] [IsIntegral (pullback f b)]

/-- A compatible isomorphism of field-valued base points identifies the gonalities of their
integral fibres, with each gonality measured over its own coefficient field. -/
theorem gonality_eq_of_fibres_of_fieldEquiv (σ : k ≃+* K)
    (h : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a = b) :
    letI : (pullback f a).Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
    letI : (pullback f b).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
    gonality k (pullback f a).functionField = gonality K (pullback f b).functionField := by
  let : (pullback f a).Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
  let : (pullback f b).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let B := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  have hB : B.hom ≫ a = b := h
  have hBi : B.inv ≫ b = a := by rw [← hB, Iso.inv_hom_id_assoc]
  let e : pullback f b ≅ pullback f a :=
    { hom := pullback.map f b f a (𝟙 _) B.hom (𝟙 _) (by simp) (by simpa using hB.symm)
      inv := pullback.map f a f b (𝟙 _) B.inv (𝟙 _) (by simp) (by simpa using hBi.symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
  refine gonality_eq_of_scheme_iso_over_fieldEquiv σ e ?_
  exact pullback.lift_snd _ _ _

end Fibres

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The extension of scalars of a scheme over a field. -/
abbrev extendConstants (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)

instance extendConstants_over (K : Type u) [Field K] [Algebra k K] :
    (extendConstants (k := k) X K).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

instance extendConstants_isIntegral (K : Type u) [Field K] [Algebra k K] :
    IsIntegral (extendConstants (k := k) X K) :=
  pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K (Spec.algebraMap k K)

variable [IsIntegral X] (K : Type u) [Field K] [Algebra k K] [Algebra.IsSeparable k K]

attribute [local instance] Algebra.TensorProduct.rightAlgebra Algebra.TensorProduct.right_isScalarTower

local notation "Fₓ" => X.functionField
local notation "Qₓ" => FractionRing (Fₓ ⊗[k] K)

/-- Algebraic separable base change does not increase the gonality of a geometrically integral
one-variable function field, including for a nonproper model. -/
theorem gonality_extendConstants_le (hF : IsFunctionField k Fₓ) :
    gonality K (extendConstants (k := k) X K).functionField ≤ gonality k Fₓ := by
  let := ConstantExtension.Internal.baseAlgebra (k := k) (F := Fₓ) (K := K) (Q := Qₓ)
  obtain ⟨_, _⟩ := ConstantExtension.Internal.baseAlgebra_isScalarTowers
    (k := k) (F := Fₓ) (K := K) (Q := Qₓ)
  have hcomp : constantCompositum Fₓ K Qₓ = ⊤ :=
    constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k)
  have hcart : IsPullback (pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K))
      (extendConstants (k := k) X K ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨e⟩ := nonempty_functionField_algEquiv_of_isPullback hcart hcomp
  exact e.gonality_eq.trans_le <|
    gonality_le_of_separable_constant_extension hF
      (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (X := X)) hcomp

/-- After a separable algebraic extension of the constants, the gonality of a geometrically
integral curve is attained over a finite intermediate extension containing any prescribed finite
intermediate extension. -/
theorem exists_finite_extendConstants_gonality_eq (hF : IsFunctionField k Fₓ)
    (M₀ : IntermediateField k K) [FiniteDimensional k M₀] :
    ∃ M : IntermediateField k K, M₀ ≤ M ∧ FiniteDimensional k M ∧
      gonality M (extendConstants (k := k) X M).functionField =
        gonality K (extendConstants (k := k) X K).functionField := by
  let := ConstantExtension.Internal.baseAlgebra (k := k) (F := Fₓ) (K := K) (Q := Qₓ)
  obtain ⟨_, _⟩ := ConstantExtension.Internal.baseAlgebra_isScalarTowers
    (k := k) (F := Fₓ) (K := K) (Q := Qₓ)
  have hcomp : constantCompositum Fₓ K Qₓ = ⊤ :=
    constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k)
  obtain ⟨M, hM, hfin, _, _, hgon⟩ := exists_finite_constantSubfield_gonality_eq hF
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (X := X)) hcomp M₀
  let FM := constantCompositum Fₓ M Qₓ
  let := constantCompositumAlgebra Fₓ M Qₓ
  have := isScalarTower_constantCompositum Fₓ M Qₓ
  have := isScalarTower_base_constantCompositum k Fₓ M Qₓ
  have hFM : constantCompositum Fₓ M FM = ⊤ := (constantCompositum_eq_top_iff Fₓ M Qₓ FM).mpr rfl
  have hcart (L : Type u) [Field L] [Algebra k L] :
      IsPullback (pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k L))
        (extendConstants (k := k) X L ↘ Spec (.of L)) (X ↘ Spec (.of k)) (Spec.algebraMap k L) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨eM⟩ := nonempty_functionField_algEquiv_of_isPullback (hcart M) hFM
  obtain ⟨eK⟩ := nonempty_functionField_algEquiv_of_isPullback (hcart K) hcomp
  exact ⟨M, hM, hfin, eM.gonality_eq.trans (hgon.trans eK.gonality_eq.symm)⟩

/-- A bound holding after every finite extension of the coefficients also holds over their
separable algebraic closure, or any intermediate separable algebraic extension. -/
theorem gonality_extendConstants_of_forall_finite (hF : IsFunctionField k Fₓ)
    (M₀ : IntermediateField k K) [FiniteDimensional k M₀] {P : ℕ → Prop}
    (h : ∀ M : IntermediateField k K, M₀ ≤ M → FiniteDimensional k M →
      P (gonality M (extendConstants (k := k) X M).functionField)) :
    P (gonality K (extendConstants (k := k) X K).functionField) := by
  obtain ⟨M, hM, hfin, hgon⟩ := exists_finite_extendConstants_gonality_eq X K hF M₀
  exact hgon ▸ h M hM hfin

#print axioms gonality_eq_of_scheme_iso_over_fieldEquiv
#print axioms gonality_eq_of_fibres_of_fieldEquiv
#print axioms gonality_extendConstants_le
#print axioms exists_finite_extendConstants_gonality_eq
#print axioms gonality_extendConstants_of_forall_finite

end

end Theorem12.OpenSpecialization
