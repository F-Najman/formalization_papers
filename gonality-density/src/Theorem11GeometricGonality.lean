import SurfaceFrobeniusProjection
import Lemma43Intersection
import SupersingularGonality
import GonalityFiniteProjectiveDVR
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree

/-! # The geometric gonality threshold in the proof of Theorem 1.1 -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Theorem11
noncomputable section
universe u

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
  {C₀ : Scheme.{u}} (c₀ : C₀ ⟶ Spec (.of k)) [IsProper c₀]
  [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
local notation "g" => Spec.algebraMap k K
local notation "C" => pullback c₀ g
local notation "c" => pullback.snd c₀ g

/-- Lemma 3.1 on an arbitrary smooth proper curve over the finite field,
with the actual geometric Frobenius and an arbitrary geometric automorphism. -/
theorem geometric_agreement_gonality (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) (hpos : 0 < e)
    {ι : Type*} (S : Finset ι) (x : ι → (Spec (.of K) ⟶ C))
    (hx : ∀ l, x l ≫ c = 𝟙 _)
    (hdist : ∀ l ∈ S, ∀ t ∈ S, l ≠ t → x l (closedPoint K) ≠ x t (closedPoint K))
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    (hAgree : ∀ l ∈ S, x l ≫ τ = x l ≫ baseChangedFrobenius g e he c₀) :
    S.card ≤ (p ^ e + 1) * fieldMorphismGonality c := by
  let _ : Scheme.Over C (Spec (.of K)) := ⟨c⟩
  let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsRegular C := IsRegular.of_smooth c
  have : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper c)
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := inferInstanceAs (SmoothOfRelativeDimension 1 c)
  have : (C).IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have : Scheme.IsSeparated C := Scheme.IsSeparated.of_isSeparated c
  let F := baseChangedFrobenius g e he c₀
  have hF : F = geometricQPowerFrobenius c₀ g e he := by
    apply pullback.hom_ext <;> simp [F, geometricQPowerFrobenius, baseChangedFrobenius]
  obtain ⟨hfin,hflat,hr⟩ := geometricQPowerFrobenius_finite_flat_rank c₀ g p 1 e he
  rw [← hF] at hfin hflat hr
  have hdom : IsDominant F := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace F F.isOpenMap⟩
  have : F.IsOver (Spec (.of K)) := ⟨baseChangedFrobenius_snd ..⟩
  have : (asIso τ).hom.IsOver (Spec (.of K)) := ⟨hτ⟩
  have hdeg : Module.finrank (F.functionFieldAlgHom K).fieldRange (C).functionField = p^e :=
    (F.finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint (C : Scheme.{u}))).symm.trans (by simpa [he] using hr (genericPoint (C : Scheme.{u})))
  let a (i : S) : CodimensionOnePoint C := ⟨x i.val (closedPoint K),
    Scheme.IsCurveOver.coheight_section_eq_one K (hx i.val)⟩
  let b (i : S) : CodimensionOnePoint C := ⟨(x i.val ≫ τ) (closedPoint K),
    Scheme.IsCurveOver.coheight_section_eq_one K (by
      change (x i.val ≫ τ) ≫ c = 𝟙 _
      rw [Category.assoc, hτ, hx])⟩
  let j : S ↪ CodimensionOnePoint C := ⟨a, fun i t ht ↦ Subtype.ext (by
    by_contra hn
    exact hdist _ i.property _ t.property hn (congrArg Subtype.val ht))⟩
  have hq : 1 < p^e := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h := NajmanSupersingular.card_le_mul_gonality_of_scheme_agreement C
    (Scheme.IsCurveOver.isFunctionField (k := K) (X := C)) _ hq F (asIso τ) hdeg j b b
    (fun i ↦ congrArg (fun m : Spec (.of K) ⟶ C ↦ m (closedPoint K)) (hAgree i.val i.property).symm)
    (fun _ ↦ rfl) rfl
  simpa only [Fintype.card_coe, fieldMorphismGonality] using h

/-- A degree strictly below the density threshold is also below the geometric gonality. -/
theorem lt_gonality_of_density_threshold {q S d γ : ℕ}
    (hgon : S ≤ (q+1)*γ) (hd : (Real.sqrt q+1)^2 * d < S) : d < γ := by
  by_contra! h
  have hle : (S : ℝ) ≤ ((q : ℝ)+1)*d := by exact_mod_cast hgon.trans (Nat.mul_le_mul_left _ h)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), mul_nonneg (Real.sqrt_nonneg q) (Nat.cast_nonneg d),
    congrArg (· * (d : ℝ)) (Real.sq_sqrt (Nat.cast_nonneg q))]

#print axioms geometric_agreement_gonality
#print axioms lt_gonality_of_density_threshold
end
end Theorem11
