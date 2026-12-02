import DensityCubeOrderedModels
import DensityCubeGrauertKernel
import DensityCubeCechSectionLift
import DensityCubeDegreeZeroCycles
import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity

/-! # Actual local sections from constant fibre degree-zero cohomology -/

open AlgebraicGeometry CategoryTheory Limits Opposite ComplexShape
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings TensorProduct

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hFin : ∀ n, Module.Finite R (Cohomology M n))

local notation "Base" => Spec (CommRingCat.of R)
local notation "f" => X ↘ Base
local notation "κ" p => (PrimeSpectrum.asIdeal p).ResidueField
local notation "b" p => Spec.algebraMap R (κ p)
local notation "g" p => pullback.fst (f) (b p)
local notation "q" p => pullback.snd (f) (b p)
local notation "K" => (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)

include U hU hcover hFlat hFin in
set_option maxHeartbeats 2600000 in
/-- Constant positive fibre (H^0) on a reduced base gives a global section whose canonical
pullback to any chosen fibre is nonzero. The proof follows the actual maps from the
finite projective model to the ordinary Čech complex and then to sections of the sheaf. -/
theorem exists_nonzero_actual_fibreSection_of_constant_cohomology_zero
    (n : ℕ) (hn : 0 < n)
    (hConst : ∀ p : PrimeSpectrum R,
      letI : (pullback (f) (b p)).Over (Spec (.of (κ p))) := ⟨q p⟩
      Module.finrank (κ p) (Cohomology ((Scheme.Modules.pullback (g p)).obj M) 0) = n)
    (p : PrimeSpectrum R) :
    ∃ s : Γ(M, ⊤), (g p).pullbackSections M ⊤ s ≠ 0 := by
  obtain ⟨P, ψ, hPGE, _, hP, _, hψ, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hFlat hFin
  have hNeg : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  let d := (P.d 0 1).hom
  have hDim (r : PrimeSpectrum R) :
      Module.finrank (κ r) (LinearMap.ker (d.baseChange (κ r))) = n := by
    let : (pullback (f) (b r)).Over (Spec (.of (κ r))) := ⟨q r⟩
    let H : IsPullback (g r) (q r) (f) (b r) := IsPullback.of_hasPullback _ _
    obtain ⟨e⟩ := hPY (κ r) (pullback (f) (b r)) (g r) H 0
    have eh := P.finrank_homology_extendScalars_eq (i := -1) (j := 0) (k := 1)
      (by simp) (by simp) r
    rw [hNeg, ModuleCat.hom_zero, LinearMap.baseChange_zero] at eh
    have hi : Function.Injective (LinearMap.range
        (0 : (κ r) ⊗[R] (P.X (-1)) →ₗ[κ r] (κ r) ⊗[R] (P.X 0))).mkQ := by
      apply (LinearMap.ker_eq_bot).mp
      simp
    exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.trans
      (eh.symm.trans (e.finrank_eq.trans (hConst r)))
  have hP₀ : Module.Finite R (P.X 0) := (hP 0).1
  have hP₁ : Module.Finite R (P.X 1) := (hP 1).1
  have hP' : Module.Projective R (P.X 1) := (hP 1).2
  obtain ⟨x, hx⟩ := exists_nonzero_kernel_vector_on_fibre_of_constant_finrank d n hn hDim p
  have hdx : (P.d 0 1).hom (x : P.X 0) = 0 := x.property
  let F := ModuleCat.extendScalars (algebraMap R (κ p))
  let F' := F.mapHomologicalComplex (.up ℤ)
  let x' : F.obj (P.X 0) := (1 : κ p) ⊗ₜ[R, algebraMap R (κ p)] (x : P.X 0)
  have hx' : x' ≠ 0 := by
    intro h₀
    apply hx
    have hc := congrArg (fun z : F.obj (P.X 0) ↦
      (ModuleCat.extendScalarsAlgebraMapIso (S := κ p) (P.X 0)).hom z) h₀
    exact (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := κ p) (P.X 0) 1
      (x : P.X 0)).symm.trans (hc.trans (map_zero _))
  let e := fullCubeCechHomotopyEquiv (R := R) U M
  let φ := ψ ≫ e.inv
  let e₀ := HomologicalComplex.extendXIso (K) embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := HomologicalComplex.extendXIso (K) embeddingUpNat (embeddingUpNat_f 1)
  let c := e₀.hom.hom ((φ.f 0).hom (x : P.X 0))
  have hExt : ((K).extend embeddingUpNat).d 0 1 ≫ e₁.hom = e₀.hom ≫ (K).d 0 1 := by
    have h := HomologicalComplex.extend_d_eq (K) embeddingUpNat
      (i' := (0 : ℤ)) (j' := (1 : ℤ)) (i := (0 : ℕ)) (j := (1 : ℕ)) rfl rfl
    change _ = e₀.hom ≫ (K).d 0 1 ≫ e₁.inv at h
    rw [h]
    simp only [Category.assoc, e₁.inv_hom_id, Category.comp_id]
  have hc : ((K).d 0 1).hom c = 0 := by
    have hEq : φ.f 0 ≫ e₀.hom ≫ (K).d 0 1 =
        P.d 0 1 ≫ φ.f 1 ≫ e₁.hom := by
      rw [← hExt, ← Category.assoc, φ.comm, Category.assoc]
    have h := congrArg (fun u : P.X 0 ⟶ (K).X 1 ↦ u.hom (x : P.X 0)) hEq
    change (K).d 0 1 (e₀.hom (φ.f 0 (x : P.X 0))) =
      e₁.hom (φ.f 1 (P.d 0 1 (x : P.X 0))) at h
    have hz : P.d 0 1 (x : P.X 0) = 0 := hdx
    rw [hz, map_zero, map_zero] at h
    exact h
  have hp : QuasiIso (F'.map ψ) := hψ (κ p) (algebraMap R (κ p))
  let ef := F.mapHomotopyEquiv e
  have he : QuasiIso (F'.map e.inv) := ef.quasiIso_inv
  have hφ : QuasiIso (F'.map φ) := by dsimp only [φ]; rw [Functor.map_comp]; infer_instance
  have hNeg' : (F'.obj P).d (-1) 0 = 0 := by
    change F.map (P.d (-1) 0) = 0
    rw [hNeg, Functor.map_zero]
  have hCycle : ((F'.obj P).d 0 1).hom x' = 0 :=
    (ModuleCat.ExtendScalars.map_tmul (algebraMap R (κ p)) (P.d 0 1) 1 (x : P.X 0)).trans
      (by rw [hdx, TensorProduct.tmul_zero])
  have hSurvives : ((1 : κ p) ⊗ₜ[R, algebraMap R (κ p)] c :
      F.obj ((K).X 0)) ≠ 0 := by
    intro hZero
    have hEq : (F.map e₀.hom).hom (((F'.map φ).f 0).hom x') = 0 := by
      change (F.map (φ.f 0) ≫ F.map e₀.hom) x' = 0
      rw [← F.map_comp]
      exact (ModuleCat.ExtendScalars.map_tmul (algebraMap R (κ p))
        (φ.f 0 ≫ e₀.hom) 1 (x : P.X 0)).trans hZero
    have hφ₀ : ((F'.map φ).f 0).hom x' = 0 :=
      (ModuleCat.mono_iff_injective (F.map e₀.hom)).mp inferInstance
        (hEq.trans (map_zero _).symm)
    exact hx' (eq_zero_of_degreeZero_cycle_mapping_zero (F'.map φ) hNeg' x' hCycle hφ₀)
  let : (pullback (f) (b p)).Over (Spec (.of (κ p))) := ⟨q p⟩
  let H : IsPullback (g p) (q p) (f) (b p) := IsPullback.of_hasPullback _ _
  exact exists_nonzero_pullbackSection_of_cechZeroSurvives (R := R) (S := κ p) U M H hU hcover c hc hSurvives

#print axioms exists_nonzero_actual_fibreSection_of_constant_cohomology_zero

end
end GonalityDensity
