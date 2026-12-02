import AffineReductionSections
import DVRChartIdempotentLifting
import DVRProperGlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange

/-!
# Connectedness of a principal closed fibre from a two-affine cover
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry Scheme.Modules

namespace NajmanSupersingular.YOneModel

noncomputable section

universe u

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
section ChartAlgebras

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private abbrev sectionAlg (U : X.Opens) : Algebra R Γ(X, U) :=
  ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra

local instance (U : X.Opens) : Algebra R Γ(X, U) := sectionAlg U

private theorem chartCoefficients_eq (U : X.Opens) :
    chartCoefficients (X ↘ Spec (.of R)) U = algebraMap R Γ(X, U) :=
  congrArg CommRingCat.Hom.hom (X.baseRingToStructurePresheaf_app_eq_appLE R U).symm

private def sectionRestriction {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →ₐ[R] Γ(X, V) where
  toRingHom := (X.presheaf.map (homOfLE h).op).hom
  commutes' r := by
    have he : (X.baseRingToStructurePresheaf R).app (op U) ≫
        X.presheaf.map (homOfLE h).op = (X.baseRingToStructurePresheaf R).app (op V) := by
      simpa using ((X.baseRingToStructurePresheaf R).naturality (homOfLE h).op).symm
    exact congrArg (fun m : CommRingCat.of R ⟶ Γ(X, V) ↦ m.hom r) he

private theorem sectionsDifference_noetherian [IsNoetherianRing R] (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hm : Module.Finite R (Cohomology (structureModule X) 1)) :
    IsNoetherian R (Γ(X, U ⊓ V) ⧸ LinearMap.range
      (chartRestrictionDifference
        (sectionRestriction (R := R) (U := U) (V := U ⊓ V) inf_le_left)
        (sectionRestriction (R := R) (U := V) (V := U ⊓ V) inf_le_right))) := by
  let M := structureModule X
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ Module.compHom _
    ((X.baseRingToStructurePresheaf R).app (op W)).hom
  let : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) :=
    fun _ ↦ isScalarTower_sections R M _
  let : IsScalarTower R Γ(X, ⊤) (Cohomology M 1) := isScalarTower_cohomology R X M 1
  let d := mayerVietorisSectionsDifferenceLinear M U V
  let δ := chartRestrictionDifference (sectionRestriction (R := R) (U := U) (V := U ⊓ V) inf_le_left)
    (sectionRestriction (R := R) (U := V) (V := U ⊓ V) inf_le_right)
  let e := sectionsQuotientLinearEquivCohomologyOne M U V hUV
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0)
  let I : Submodule R Γ(M, U ⊓ V) := LinearMap.range δ
  have hRange : I = (LinearMap.range d).restrictScalars R := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
  let e' := (Submodule.quotEquivOfEq _ _ hRange).trans
    ((Submodule.Quotient.restrictScalarsEquiv R _).trans (e.restrictScalars R))
  let _ : Module.Finite R (Cohomology M 1) := hm
  exact isNoetherian_of_injective e'.toLinearMap e'.injective

private theorem pullback_restrict {Y : Scheme.{u}} (g : Y ⟶ X) {U V : X.Opens}
    (h : V ≤ U) (a : Γ(X, U)) :
    chartPullback g V (X.presheaf.map (homOfLE h).op a) =
      Y.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono (f := g)) h)).op
        (chartPullback g U a) := by
  change (X.presheaf.map (homOfLE h).op ≫ g.app V) a =
    (g.app U ≫ Y.presheaf.map (homOfLE (Scheme.Hom.preimage_mono (f := g) h)).op) a
  rw [g.app_eq_appLE, Scheme.Hom.map_appLE, g.app_eq_appLE, Scheme.Hom.appLE_map]

private theorem restrict_commuting_pair (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (a : Γ(X, U)) (b : Γ(X, V))
    (h : sectionRestriction (R := R) (U := U) (V := U ⊓ V) inf_le_left a =
      sectionRestriction (R := R) (U := V) (V := U ⊓ V) inf_le_right b) :
    ∃ s : Γ(X, ⊤), X.presheaf.map U.leTop.op s = a ∧ X.presheaf.map V.leTop.op s = b := by
  let M := structureModule X
  let a' : Γ(M, U) := a
  let b' : Γ(M, V) := b
  have hz : mayerVietorisSectionsDifferenceLinear M U V (a', b') = 0 := by
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
    exact sub_eq_zero.mpr h
  obtain ⟨s, hs⟩ := (exact_mayerVietorisSectionsRestrictionLinear M U V hUV (a', b')).mp hz
  exact ⟨s, congrArg Prod.fst hs, congrArg Prod.snd hs⟩

private theorem global_eq_of_restrict_pair {Y : Scheme.{u}} (U V : Y.Opens)
    (hUV : U ⊔ V = ⊤) {a b : Γ(Y, ⊤)}
    (hU : Y.presheaf.map U.leTop.op a = Y.presheaf.map U.leTop.op b)
    (hV : Y.presheaf.map V.leTop.op a = Y.presheaf.map V.leTop.op b) : a = b :=
  mayerVietorisSectionsRestrictionLinear_injective (structureModule Y) U V hUV (Prod.ext hU hV)

variable {K : Type u} [Field K] [Algebra R K]

local notation "BF" => (X ↘ Spec (CommRingCat.of R))
local notation "q" => algebraMap R K
local notation "c" => Spec.map (CommRingCat.ofHom q)
local notation "CF" => pullback BF c
local notation "g" => pullback.fst BF c

/-- Every idempotent on the principal closed fibre lifts to a global function if the first
cohomology of the total scheme is finite and the total scheme is covered by two affine opens
with affine intersection. -/
theorem exists_globalLift_of_principalClosedFiber_idempotent [IsNoetherianRing R]
    (hq : Function.Surjective q) (π : R) (hπ : RingHom.ker q = Ideal.span {π})
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (U ⊓ V)) (hm : Module.Finite R (Cohomology (structureModule X) 1))
    (u : Γ(CF, ⊤)) (hu : IsIdempotentElem u) : ∃ a : Γ(X, ⊤), (Scheme.Hom.appTop g) a = u := by
  let Y : Scheme := CF
  let H := IsPullback.of_hasPullback BF c
  have he (Z : X.Opens) :
      (chartPrincipal (T := Γ(X, Z)) π) ^ 1 =
        (RingHom.ker q).map (chartCoefficients BF Z) := by
    rw [pow_one, hπ, Ideal.map_span, Set.image_singleton, chartCoefficients_eq]
    rfl
  have hExist (Z : X.Opens) (hZ : IsAffineOpen Z) :
      ∃ e : (Γ(X, Z) ⧸ (chartPrincipal π : Ideal Γ(X, Z)) ^ 1) ≃+* Γ(CF, g ⁻¹ᵁ Z),
        ∀ a, e (Ideal.Quotient.mk _ a) = chartPullback g Z a := by
    obtain ⟨e, heq⟩ := exists_chartReductionRingEquiv H hq hZ
    exact ⟨(Ideal.quotEquivOfEq (he Z)).trans e, fun a ↦ congrArg (· a) heq⟩
  obtain ⟨eU, heU⟩ := hExist U hU
  obtain ⟨eV, heV⟩ := hExist V hV
  obtain ⟨eW, heW⟩ := hExist (U ⊓ V) hW
  let pU := Y.presheaf.map (g ⁻¹ᵁ U).leTop.op
  let pV := Y.presheaf.map (g ⁻¹ᵁ V).leTop.op
  let uU := eU.symm (pU u)
  let uV := eV.symm (pV u)
  let r := sectionRestriction (R := R) (U := U) (V := U ⊓ V) inf_le_left
  let s := sectionRestriction (R := R) (U := V) (V := U ⊓ V) inf_le_right
  have huU : IsIdempotentElem uU := (hu.map pU.hom).map eU.symm.toRingHom
  have huV : IsIdempotentElem uV := (hu.map pV.hom).map eV.symm.toRingHom
  have hcomm {Z W : X.Opens} (h : W ≤ Z)
      (e1 : (Γ(X, Z) ⧸ (chartPrincipal π : Ideal Γ(X, Z)) ^ 1) ≃+* Γ(CF, g ⁻¹ᵁ Z))
      (e2 : (Γ(X, W) ⧸ (chartPrincipal π : Ideal Γ(X, W)) ^ 1) ≃+* Γ(CF, g ⁻¹ᵁ W))
      (h1 : ∀ a, e1 (Ideal.Quotient.mk _ a) = chartPullback g Z a)
      (h2 : ∀ a, e2 (Ideal.Quotient.mk _ a) = chartPullback g W a)
      (a : Γ(X, Z) ⧸ (chartPrincipal π : Ideal Γ(X, Z)) ^ 1) :
      e2 (chartRestrictionQuotient π 1 (sectionRestriction (R := R) h) a) =
        Y.presheaf.map (homOfLE (Scheme.Hom.preimage_mono (f := g) h)).op (e1 a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change e2 (Ideal.Quotient.mk _ (sectionRestriction (R := R) h a)) = _
    rw [h2, h1]
    exact pullback_restrict g h a
  have hEqual : chartRestrictionQuotient π 1 r uU = chartRestrictionQuotient π 1 s uV := by
    apply eW.injective
    rw [hcomm inf_le_left eU eW heU heW, hcomm inf_le_right eV eW heV heW]
    simp only [uU, uV, eU.apply_symm_apply, eV.apply_symm_apply, pU, pV,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have : IsNoetherian R (Γ(X, U ⊓ V) ⧸ LinearMap.range (chartRestrictionDifference r s)) :=
    sectionsDifference_noetherian U V hUV hU hV hm
  obtain ⟨a, b, hab, ha, hb⟩ := exists_chart_pair_lift_of_idempotent r s π uU uV huU huV hEqual
  obtain ⟨t, htU, htV⟩ := restrict_commuting_pair U V hUV a b hab
  refine ⟨t, global_eq_of_restrict_pair (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ?_ ?_ ?_⟩
  · rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]
  · have h := pullback_restrict g (U.leTop.le) t
    change chartPullback g U (X.presheaf.map U.leTop.op t) = pU ((Scheme.Hom.appTop g) t) at h
    rw [← h, htU, ← heU, ha, eU.apply_symm_apply]
  · have h := pullback_restrict g (V.leTop.le) t
    change chartPullback g V (X.presheaf.map V.leTop.op t) = pV ((Scheme.Hom.appTop g) t) at h
    rw [← h, htV, ← heV, hb, eV.apply_symm_apply]

/-- Under the same two-affine hypotheses, constant functions on the total scheme imply
connectedness of a nonempty principal closed fibre. -/
theorem principalClosedFiber_connectedSpace [IsNoetherianRing R] [Nonempty (CF : Scheme)]
    (hq : Function.Surjective q) (π : R) (hπ : RingHom.ker q = Ideal.span {π})
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (U ⊓ V)) (hm : Module.Finite R (Cohomology (structureModule X) 1))
    (ha : Function.Surjective (baseRingToGlobalSections R X)) : ConnectedSpace (CF : Scheme) := by
  let _ : Scheme.Over CF (Spec (.of K)) := ⟨pullback.snd BF c⟩
  apply connectedSpace_of_globalIdempotents
  intro u hu
  obtain ⟨t, ht⟩ := exists_globalLift_of_principalClosedFiber_idempotent hq π hπ U V hUV hU hV hW hm u hu
  obtain ⟨r, rfl⟩ := ha t
  rw [appTop_baseRingToGlobalSections_of_isPullback (R' := K) (IsPullback.of_hasPullback BF c)] at ht
  let a := baseRingToGlobalSections K CF
  have h : q r * q r = q r := a.injective (by
    rw [map_mul]
    change a (q r) * a (q r) = a (q r)
    rw [ht]
    exact hu)
  have hz : q r * (q r - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    rw [← ht, hz, map_zero]
  · right
    rw [← ht, sub_eq_zero.mp hz, map_one]

end ChartAlgebras

#print axioms exists_globalLift_of_principalClosedFiber_idempotent
#print axioms principalClosedFiber_connectedSpace

end
end NajmanSupersingular.YOneModel
