import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.ScalarQuotient
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme Scheme.Modules TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules Opposite
open scoped Pointwise

universe u

namespace Theorem11

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] (M : X.Modules) (r : R)

local notation "f" => baseRingToGlobalSections R X r

/-- Nakayama upgrades vanishing after reduction by a nonunit to vanishing on the model,
provided first cohomology is finite over the base ring. -/
theorem subsingleton_cohomology_one_of_scalarQuotient [Mono (M.globalSectionsSmul f)]
    [Module.Finite R (Cohomology M 1)]
    (hr : r ∈ IsLocalRing.maximalIdeal R)
    (h : Subsingleton (Cohomology (M.scalarQuotient f) 1)) :
    Subsingleton (Cohomology M 1) := by
  let := h
  have hsurj : Function.Surjective fun x : Cohomology M 1 => r • x := by
    intro x
    obtain ⟨y, hy⟩ := (M.exact_smul_cohomologyMapLinear f 1 x).mp (Subsingleton.elim _ _)
    exact ⟨y, (base_smul_cohomology R X M 1 r y).trans hy⟩
  let P : Submodule R (Cohomology M 1) := ⊤
  have hP : P = r • P := by
    apply (top_unique ?_).symm
    intro x _
    obtain ⟨y, rfl⟩ := hsurj x
    exact Submodule.smul_mem_pointwise_smul y r P trivial
  have hbot : P = ⊥ := Submodule.eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator
    Module.Finite.fg_top hP (IsLocalRing.maximalIdeal_le_jacobson _ hr)
  refine ⟨fun x y => ?_⟩
  have hz (z : Cohomology M 1) : z = 0 := by
    have hz : z ∈ P := trivial
    rw [hbot, Submodule.mem_bot] at hz
    exact hz
  rw [hz x, hz y]

/-- Every section of the scalar quotient lifts under the same finiteness and vanishing
hypotheses. -/
theorem surjective_sections_scalarQuotient [Mono (M.globalSectionsSmul f)]
    [Module.Finite R (Cohomology M 1)]
    (hr : r ∈ IsLocalRing.maximalIdeal R)
    (h : Subsingleton (Cohomology (M.scalarQuotient f) 1)) :
    Function.Surjective ⇑((cokernel.π (M.globalSectionsSmul f)).app ⊤) :=
  sections_surjective (TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f))
    (subsingleton_cohomology_one_of_scalarQuotient M r hr h)

section SpecialFibre

variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))]

local notation "g" => (X ↘ Spec (CommRingCat.of R))
local notation "i" => specialFiberι R g
local notation "scalar" r => baseRingToGlobalSections R X r

private theorem ker_specialFiberι_eq_uniformizer (r : R)
    (hr : IsLocalRing.maximalIdeal R = Ideal.span {r}) :
    (i).ker = IdealSheafData.ofIdealTop (Ideal.span {(scalar r)}) := by
  have := isClosedImmersion_Spec_map_residue R
  rw [specialFiberι, Scheme.Hom.ker_pullback_fst_Spec_map, CommRingCat.hom_ofHom,
    IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue, hr,
    Ideal.map_span, Set.image_singleton]
  rfl

omit [IsLocalRing R] in
set_option backward.isDefEq.respectTransparency false in
private theorem mono_uniformizer [Flat g] (E : FiniteLocallyFreeSheaf X) (r : R)
    (hreg : IsSMulRegular R r) : Mono (E.obj.globalSectionsSmul (scalar r)) := by
  let M := E.obj
  apply (SheafOfModules.forget _).mono_of_mono_map
  refine PresheafOfModules.mono_of_injective fun V => ?_
  induction V using Opposite.rec with | op V => ?_
  change Function.Injective ((M.globalSectionsSmul (scalar r)).app V)
  intro x y hxy
  apply sections_ext_of_isAffineOpen
  intro U hU hUV
  let j := (homOfLE hUV).op
  let t := X.presheaf.map U.leTop.op (scalar r)
  let : Module.Projective Γ(X, U) Γ(M, U) :=
    ((M.isFiniteLocallyFree_iff_forall_isAffineOpen).mp E.property U hU).2
  have ht : IsSMulRegular Γ(X, U) t :=
    (g).isSMulRegular_map_appTop (Scheme.isSMulRegular_ΓSpecIso_inv hreg) ⟨U, hU⟩
  have hscalar : IsSMulRegular Γ(M, U) t :=
    Module.Flat.isSMulRegular_of_isRegular
      ⟨ht, fun x y h => ht (by
        change t * x = t * y
        rwa [mul_comm t x, mul_comm t y])⟩
  apply hscalar
  change t • M.presheaf.map j x = t • M.presheaf.map j y
  have e (z : Γ(M, V)) :
      (M.globalSectionsSmul (scalar r)).app U (M.presheaf.map j z) =
        M.presheaf.map j ((M.globalSectionsSmul (scalar r)).app V z) :=
    (M.globalSectionsSmul (scalar r)).mapPresheaf.naturality_apply j z
  exact (e x).trans ((congrArg (M.presheaf.map j) hxy).trans (e y).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_specialFiber_unit_scalarQuotient (M : X.Modules) [M.IsQuasicoherent]
    (r : R) (hr : IsLocalRing.maximalIdeal R = Ideal.span {r}) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app (M.scalarQuotient (scalar r))) := by
  let Q := M.scalarQuotient (scalar r)
  let q : M ⟶ Q := cokernel.π (M.globalSectionsSmul (scalar r))
  have hq : Q.globalSectionsSmul (scalar r) = 0 := by
    apply (cancel_epi q).mp
    rw [← globalSectionsSmul_naturality, comp_zero]
    exact cokernel.condition _
  have := isClosedImmersion_specialFiberι R g
  apply isIso_unit_app_of_ker_ideal_le_annihilator i Q
  intro U
  rw [ker_specialFiberι_eq_uniformizer R r hr, IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  refine Module.mem_annihilator.mpr fun x => ?_
  exact congrArg (fun η : Q ⟶ Q => η.app U.val x) hq

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_specialFiber_pullback_scalarQuotient_π (M : X.Modules)
    (r : R) (hr : IsLocalRing.maximalIdeal R = Ideal.span {r}) :
    IsIso ((Scheme.Modules.pullback i).map (cokernel.π (M.globalSectionsSmul (scalar r)))) := by
  have ha : (i).appTop (scalar r) = 0 := by
    have h := (IdealSheafData.ofIdealTop_le_ker_iff i (Ideal.span {(scalar r)})).mp
      (ker_specialFiberι_eq_uniformizer R r hr).ge
    exact h (Ideal.subset_span (Set.mem_singleton (scalar r)))
  have hz : (Scheme.Modules.pullback i).map (M.globalSectionsSmul (scalar r)) = 0 := by
    rw [pullback_map_globalSectionsSmul, ha, globalSectionsSmul_zero]
  let e := PreservesCokernel.iso (Scheme.Modules.pullback i) (M.globalSectionsSmul (scalar r))
  have := cokernel.π_of_zero hz
  have h : (Scheme.Modules.pullback i).map (cokernel.π (M.globalSectionsSmul (scalar r))) =
      cokernel.π ((Scheme.Modules.pullback i).map (M.globalSectionsSmul (scalar r))) ≫ e.inv := by
    dsimp only [e]
    rw [PreservesCokernel.iso_inv, π_comp_cokernelComparison]
  rw [h]
  infer_instance

end SpecialFibre

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "g" => (X ↘ Spec (CommRingCat.of R))
local notation "i" => specialFiberι R g
local notation "scalar" r => baseRingToGlobalSections R X r

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a finite locally free sheaf on a flat model over a DVR lift from the special
fibre when first cohomology on the fibre vanishes and first cohomology on the model is finite. -/
theorem surjective_pullbackSections_specialFiberι [Flat g]
    (E : FiniteLocallyFreeSheaf X) [Module.Finite R (Cohomology E.obj 1)]
    (h : Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj E.obj) 1)) :
    Function.Surjective ((i).pullbackSections E.obj ⊤) := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan := (IsDiscreteValuationRing.irreducible_iff_uniformizer r).mp hr
  have hmax : r ∈ IsLocalRing.maximalIdeal R :=
    hspan ▸ Ideal.subset_span (Set.mem_singleton r)
  have := isClosedImmersion_specialFiberι R g
  let M := E.obj
  let Q := M.scalarQuotient (scalar r)
  let q : M ⟶ Q := cokernel.π (M.globalSectionsSmul (scalar r))
  have := mono_uniformizer R E r (IsSMulRegular.of_ne_zero hr.ne_zero)
  let A := pullbackPushforwardAdjunction i
  have := isIso_specialFiber_unit_scalarQuotient R M r hspan
  have : IsIso ((Scheme.Modules.pullback i).map q) := isIso_specialFiber_pullback_scalarQuotient_π R M r hspan
  have : IsIso ((pushforward i).map ((Scheme.Modules.pullback i).map q)) := inferInstance
  let b := asIso ((pushforward i).map ((Scheme.Modules.pullback i).map q))
  let e : Q ≅ (pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    asIso (A.unit.app Q) ≪≫ b.symm
  have hQ : Subsingleton (Cohomology Q 1) := by
    let eH := (cohomologyFunctor X 1).mapIso e ≪≫ cohomologyPushforwardIso i ((Scheme.Modules.pullback i).obj M) 1
    exact eH.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h
  have hq : Function.Surjective (q.app ⊤) :=
    surjective_sections_scalarQuotient M r hmax hQ
  have he : A.unit.app M = q ≫ e.hom := by
    dsimp only [e, Iso.trans_hom, asIso_hom, Iso.symm_hom]
    have hn : q ≫ A.unit.app Q = A.unit.app M ≫ b.hom := A.unit.naturality q
    rw [← Category.assoc, hn, Category.assoc, b.hom_inv_id]
    exact (Category.comp_id (A.unit.app M)).symm
  change Function.Surjective ((A.unit.app M).app ⊤)
  rw [he]
  exact ((ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2).comp hq

end DVR

#print axioms subsingleton_cohomology_one_of_scalarQuotient
#print axioms surjective_sections_scalarQuotient
#print axioms surjective_pullbackSections_specialFiberι

end Theorem11
