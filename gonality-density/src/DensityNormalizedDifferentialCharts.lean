import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Differential bases selected from affine coordinates
-/

open KaehlerDifferential Module TensorProduct

namespace GonalityDensity

noncomputable section

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
set_option backward.isDefEq.respectTransparency.types false in
/-- On a smooth affine algebra, any family of coordinates spanning the Kähler
differentials contains a differential basis on some principal neighborhood of
each prime. The resulting coordinates are images of the original family. -/
theorem exists_coordinate_differential_frame_at_prime {σ : Type*}
    [Algebra.Smooth k R] (x : σ → R)
    (hx : Submodule.span R (Set.range (fun i ↦ D k R (x i))) = ⊤)
    (p : Ideal R) [p.IsPrime] :
    ∃ (d : R) (_ : d ∉ p) (n : ℕ) (j : Fin n ↪ σ),
      ∀ (T : Type*) [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
        [IsLocalization.Away d T],
        ∃ b : Basis (Fin n) T Ω[T⁄k], ∀ i, b i = D k T (algebraMap R T (x (j i))) := by
  classical
  let Rₚ := Localization.AtPrime p
  let v : σ → Ω[Rₚ⁄k] := fun i ↦ map k k R Rₚ (D k R (x i))
  have hs : Submodule.span Rₚ (Set.range v) = ⊤ := by
    let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R Rₚ
    have he := congrArg (Submodule.map e.toLinearMap)
      (TauCeti.span_one_tmul_eq_top (A := Rₚ) hx)
    rw [Submodule.map_top, LinearEquiv.range, Submodule.map_span, ← Set.range_comp] at he
    simpa [e, v, Function.comp_def] using he
  obtain ⟨γ, a, bₚ, hbₚ⟩ := Module.exists_basis_of_span_of_flat v hs
  let e : (γ →₀ R) →ₗ[R] Ω[R⁄k] :=
    Finsupp.linearCombination R fun i : γ ↦ D k R (x (a i))
  let l₁ : (γ →₀ R) →ₗ[R] (γ →₀ Rₚ) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R Rₚ)
  let l₂ : Ω[R⁄k] →ₗ[R] Ω[Rₚ⁄k] := map k k R Rₚ
  let eₚ : (γ →₀ Rₚ) →ₗ[Rₚ] Ω[Rₚ⁄k] :=
    IsLocalizedModule.mapExtendScalars p.primeCompl l₁ l₂ Rₚ e
  have heₚ : eₚ = bₚ.repr.symm := by
    ext i
    trans IsLocalizedModule.map p.primeCompl l₁ l₂ e (l₁ (Finsupp.single i 1))
    · simp [eₚ, -IsLocalizedModule.map_apply, l₁]
    · simp [l₂, e, hbₚ, v]
  have hbij : Function.Bijective eₚ := heₚ ▸ bₚ.repr.symm.bijective
  have : Finite γ := Module.Finite.finite_basis bₚ
  obtain ⟨d, hd, h⟩ := Module.FinitePresentation.exists_notMem_bijective e p l₁ l₂ hbij
  have ha : Function.Injective a := by
    intro i j hij
    apply bₚ.injective
    rw [hbₚ, hbₚ, hij]
  let : Fintype γ := Fintype.ofFinite γ
  let re := Fintype.equivFin γ
  refine ⟨d, hd, Fintype.card γ, re.symm.toEmbedding.trans ⟨a, ha⟩, ?_⟩
  intro T _ _ _ _ _
  let l₁' : (γ →₀ R) →ₗ[R] (γ →₀ T) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R T)
  let l₂' : Ω[R⁄k] →ₗ[R] Ω[T⁄k] := map k k R T
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective l₁' l₂'] at h
  let e' : (γ →₀ T) →ₗ[T] Ω[T⁄k] :=
    IsLocalizedModule.mapExtendScalars (.powers d) l₁' l₂' T e
  let b : Basis γ T Ω[T⁄k] := Basis.ofRepr (LinearEquiv.ofBijective e' h).symm
  have hb (i : γ) : b i = D k T (algebraMap R T (x (a i))) := by
    simp +zetaDelta [IsLocalizedModule.map_linearCombination]
  exact ⟨b.reindex re, fun i ↦ by simpa [re] using hb (re.symm i)⟩

end

end GonalityDensity

#print axioms GonalityDensity.exists_coordinate_differential_frame_at_prime
