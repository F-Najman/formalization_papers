import DensityCubeCechPullback
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! # Bounded models of the actual Čech restriction complexes -/

open AlgebraicGeometry CategoryTheory Limits Opposite ComplexShape
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (M : X.Modules)

local notation "P" => (sectionsBasePresheafFunctor R).obj M

/-- The ordinary Čech complex with its nonnegative indexing extended to the integers. -/
abbrev fullCubeCechInteger : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((cechComplexFunctor U).obj (P)).extend embeddingUpNat

/-- The canonical homotopy equivalence from all tuples to the strictly increasing tuples. -/
def fullCubeCechHomotopyEquiv :
    HomotopyEquiv (fullCubeCechInteger (R := R) U M) (orderedCechComplex R U M) :=
  (strictMonoCechComplexHomotopyEquiv U (P)).extend embeddingUpNat

/-- The ordered Čech complex is bounded above by one less than the number of opens. -/
theorem isStrictlyLE_orderedCubeCech [Finite ι] :
    (orderedCechComplex R U M).IsStrictlyLE (Nat.card ι - 1) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  exact (isZero_strictMonoCechComplexFunctor_obj_X U (by omega) _).of_iso
    (HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f n))

/-- Ordered geometric Čech terms are flat when all the intersections are affine and the
coefficients are flat over the base. -/
theorem flat_orderedCubeCech_X [Finite ι] [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (i : ℤ) :
    Module.Flat R ((orderedCechComplex R U M).X i) := by
  rcases lt_or_ge i 0 with hi | hi
  · have :=
      ModuleCat.subsingleton_of_isZero ((orderedCechComplex R U M).isZero_of_isStrictlyGE 0 i hi)
    infer_instance
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have := flat_cechComplexFunctor_obj_X_of_flat_stalk R U M hU (fun _ x ↦ hM x) n
  let p := ((toStrictMonoCechComplex U).app (P)).f n
  have hO : Module.Flat R (((strictMonoCechComplexFunctor U).obj (P)).X n) :=
    Module.Flat.of_retract (section_ p).hom p.hom
      (by rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id])
  exact Module.Flat.of_linearEquiv
    (HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f n)).toLinearEquiv

/-- The finite cohomology of a quasicoherent module gives finite cohomology for its bounded
ordered Čech complex on a cover with affine intersections. -/
theorem finite_homology_orderedCubeCech [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hM : ∀ i : ℕ, Module.Finite R (Cohomology M i)) (i : ℤ) :
    Module.Finite R ((orderedCechComplex R U M).homology i) := by
  rcases lt_or_ge i 0 with hi | hi
  · have : Subsingleton ((orderedCechComplex R U M).homology i) := ModuleCat.subsingleton_of_isZero
      (((orderedCechComplex R U M).sc i).isZero_homology_of_isZero_X₂
        ((orderedCechComplex R U M).isZero_of_isStrictlyGE 0 i hi))
    exact Module.Finite.of_finite
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have := hM n
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU hcover n
  exact Module.Finite.equiv e.symm

variable {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
  (g : Y ⟶ X) (hg : g ≫ (X ↘ Spec (.of R)) = Y ↘ Spec (.of R))

/-- The morphism on the bounded ordered Čech models induced by the actual geometric pullback.
The two homotopy equivalences compare it to the ordinary restriction map. -/
def orderedCubeCechPullback :
    orderedCechComplex R U M ⟶
      orderedCechComplex R (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M) :=
  (fullCubeCechHomotopyEquiv (R := R) U M).inv ≫
    HomologicalComplex.extendMap (fullCubeCechPullback g hg M U) embeddingUpNat ≫
      (fullCubeCechHomotopyEquiv (R := R) (fun i ↦ g ⁻¹ᵁ U i)
        ((Scheme.Modules.pullback g).obj M)).hom

/-- An additive coefficient functor preserves the comparison of the ordered cohomology
restriction with the corresponding ordinary Čech restriction. -/
theorem mono_homologyMap_orderedCubeCechPullback
    {S : Type v} [CommRing S] (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive] (i : ℤ)
    (h : Mono (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex.extendMap (fullCubeCechPullback g hg M U) embeddingUpNat)) i)) :
    Mono (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map (orderedCubeCechPullback U M g hg)) i) := by
  let e := F.mapHomotopyEquiv (fullCubeCechHomotopyEquiv (R := R) U M)
  let e' := F.mapHomotopyEquiv (fullCubeCechHomotopyEquiv (R := R) (fun j ↦ g ⁻¹ᵁ U j)
    ((Scheme.Modules.pullback g).obj M))
  have h₀ : QuasiIso e.inv := e.quasiIso_inv
  have h₁ : QuasiIso e'.hom := e'.quasiIso_hom
  rw [orderedCubeCechPullback, Functor.map_comp, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  change Mono (HomologicalComplex.homologyMap e.inv i ≫ _ ≫ HomologicalComplex.homologyMap e'.hom i)
  infer_instance

#print axioms flat_orderedCubeCech_X
#print axioms finite_homology_orderedCubeCech
#print axioms mono_homologyMap_orderedCubeCechPullback

end
end GonalityDensity
